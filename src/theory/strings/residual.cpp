/******************************************************************************
 * Experimental one-sided emptiness check for string constraints.
 * Derive a contradiction only if every path is blocked, including each
 * possible end-of-input. In particular, truncating a search is never a proof.
 ******************************************************************************/
#include "theory/strings/residual.h"

#include <algorithm>
#include <map>
#include <set>
#include <tuple>

#include "expr/node_algorithm.h"
#include "options/proof_options.h"
#include "options/strings_options.h"
#include "smt/env_obj.h"
#include "theory/strings/regexp_entail.h"
#include "theory/strings/regexp_operation.h"
#include "util/resource_manager.h"
#include "util/statistics_registry.h"

namespace cvc5::internal::theory::strings {
namespace {

using Word = std::u32string;

// Failure to establish an invariant or resource exhaustion is inconclusive.
struct Inconclusive
{
};
void require(bool condition)
{
  if (!condition) throw Inconclusive{};
}
Word literal(Node n)
{
  require(n.isConst() && n.getType().isString());
  return n.getConst<String>().toU32String();
}

// A pipeline of subsequential transductions. The pending string at a
// replacement stage is the longest unfinished prefix of the pattern.
// A full pattern marks a disabled (first-match only) stage.
struct Stage
{
  Word pre, post, pattern, replacement;
  bool all = false;
  size_t slot = 0;

  Word feed(Word in, Word& pending, bool first, bool last) const
  {
    if (first) in = pre + in;
    if (last) in += post;
    if (pattern.empty() || pending == pattern) return in;
    Word out;
    for (char32_t c : in)
    {
      if (pending == pattern)
      {
        out += c;
        continue;
      }
      pending += c;
      while (pattern.compare(0, pending.size(), pending) != 0)
      {
        out += pending.front();
        pending.erase(0, 1);
      }
      if (pending == pattern)
      {
        out += replacement;
        if (all) pending.clear();
      }
      require(out.size() <= 256);
    }
    if (last && pending != pattern) out += pending;
    return out;
  }
};

struct Pipe
{
  std::vector<Stage> stages;
  // Bounds on |output| - |input|, when finite.
  int low = 0, high = 0;
  bool bounded = true;

  Word feed(Word s, std::vector<Word>& buffers, bool first, bool last) const
  {
    for (const auto& op : stages)
    {
      s = op.feed(std::move(s), buffers[op.slot], first, last);
      require(s.size() <= 256);
    }
    return s;
  }
};

// Left-cancel two streams. A mismatch is permanent. An overdue constant
// offset denotes a suffix alignment that has not started yet.
struct Delay
{
  size_t skip = 0;
  bool right = false, mismatch = false, many = false;
  Word tail;
  auto key() const { return std::tie(skip, right, mismatch, many, tail); }
  bool operator<(const Delay& b) const { return key() < b.key(); }

  void advance(Word u, Word v, bool positiveEquality)
  {
    if (mismatch) return;
    size_t drop = std::min(skip, v.size());
    skip -= drop;
    v.erase(0, drop);
    if (right) std::swap(u, v);
    if (many)
    {
      // Abstract residual c+ on the leading side. For n <= |v| test
      // every c^n. For n > |v| the opposite output sees only c's.
      // Mismatches can be discarded ONLY for a required equality.
      // If the union of surviving residuals isn't covered by c+, stop.
      require(positiveEquality);
      char32_t c = tail[0];
      auto uniform = [c](const Word& w) {
        return w.find_first_not_of(c) == Word::npos;
      };
      bool alive = false;
      for (size_t n = 1; n <= v.size(); ++n)
      {
        Word w = Word(n, c) + u;
        size_t k = std::min(w.size(), v.size());
        if (w.compare(0, k, v, 0, k) != 0) continue;
        require(w.size() > v.size() && uniform(w.substr(k)));
        alive = true;
      }
      if (uniform(v))
      {
        require(uniform(u));
        alive = true;
      }
      mismatch = !alive;
      return;
    }
    u = tail + u;
    size_t k = std::min(u.size(), v.size());
    mismatch = u.compare(0, k, v, 0, k) != 0;
    if (mismatch)
    {
      tail.clear();
      return;
    }
    if (u.size() < v.size())
    {
      right = !right;
      std::swap(u, v);
    }
    tail = u.substr(k);
    if (positiveEquality && tail.size() >= 3
        && tail.find_first_not_of(tail[0]) == Word::npos)
    {
      many = true;
      tail.resize(1);
    }
    require(tail.size() <= 32);
  }
};

struct State
{
  std::vector<Word> buffers;
  std::vector<Node> languages;
  std::vector<Delay> delays;
  auto key() const { return std::tie(buffers, languages, delays); }
  bool operator<(const State& b) const { return key() < b.key(); }
};

struct Test
{
  Node atom;
  Pipe lhs, rhs;
  size_t slot = 0, count = 0;
  bool regular = false;
  bool required = false;
};

// Form a product of transducers, language derivatives and output delays.
// One input symbol is read by every test on an edge. Every state also has
// an end-of-input edge, including the initial state.
class Product : protected EnvObj
{
 public:
  Product(Env& env, Node x, size_t& fuel)
      : EnvObj(env), d_x(x), d_re(env, nullptr), d_fuel(fuel)
  {
  }

  // Certificate rows are in discovery order. Each column is one input
  // representative, in ascending order. 0 denotes an impossible transition;
  // positive entries name the successor, with state 1 the initial state.
  bool empty(const std::vector<Node>& facts, std::string* table)
  {
    State init;
    if (!start(facts, init))
    {
      if (table) *table = "!";
      return true;
    }
    std::map<State, size_t> ids{{init, 1}};
    std::vector<State> states{init};
    for (size_t i = 0; i < states.size(); ++i)
    {
      require(states.size() <= 512);
      resourceManager()->spendResource(Resource::PreprocessStep);
      State s = states[i];
      if (terminal(facts, s)) return false;
      for (char32_t c : representatives(s))
      {
        require(d_fuel > 0);
        --d_fuel;
        State t = s;
        size_t next = 0;
        if (step(t, Word(1, c), false, false))
        {
          auto ins = ids.emplace(t, states.size() + 1);
          if (ins.second) states.push_back(t);
          next = ins.first->second;
        }
        if (table) *table += std::to_string(next) + ",";
      }
      if (table) *table += ";";
    }
    return true;
  }

  // Replay, not a second call to empty(). No search or choice of hints:
  // each reachable row must reject EOF and cover exactly its alphabet.
  // A reference to an existing row is checked for full state equality.
  bool replay(const std::vector<Node>& facts, const Word& tape)
  {
    State init;
    if (!start(facts, init)) return tape == U"!";
    std::vector<State> rows{init};
    size_t pos = 0;
    for (size_t i = 0; i < rows.size(); ++i)
    {
      require(rows.size() <= 512 && !terminal(facts, rows[i]));
      for (char32_t c : representatives(rows[i]))
      {
        require(d_fuel > 0 && pos < tape.size());
        --d_fuel;
        size_t begin = pos, id = 0;
        while (pos < tape.size() && tape[pos] >= U'0' && tape[pos] <= U'9')
        {
          require(pos - begin < 3);
          id = id * 10 + (tape[pos++] - U'0');
        }
        require(pos > begin && pos < tape.size() && tape[pos++] == U',');
        State t = rows[i];
        bool live = step(t, Word(1, c), false, false);
        require(live == (id != 0) && id <= rows.size() + 1);
        if (!live) continue;
        if (id == rows.size() + 1)
          rows.push_back(t);
        else
          require(!(t < rows[id - 1]) && !(rows[id - 1] < t));
      }
      require(pos < tape.size() && tape[pos++] == U';');
    }
    return pos == tape.size();
  }

 private:
  bool start(const std::vector<Node>& facts, State& init)
  {
    for (Node n : facts) compile(n, true);
    require(!d_tests.empty() && d_tests.size() <= 16);
    init = d_init;
    return step(init, {}, true, false);
  }

  bool terminal(const std::vector<Node>& facts, State stop)
  {
    return step(stop, {}, false, true)
           && std::all_of(facts.begin(), facts.end(), [&](Node n) {
                return accepts(n, stop);
              });
  }

  std::set<char32_t> representatives(const State& s) const
  {
    // The supported operators are equivariant under permutations fixing
    // literal and live symbols, so a single fresh representative suffices.
    auto alphabet = d_letters;
    for (const auto& b : s.buffers) alphabet.insert(b.begin(), b.end());
    for (const auto& r : s.delays)
      alphabet.insert(r.tail.begin(), r.tail.end());
    char32_t fresh = 0;
    while (alphabet.count(fresh)) ++fresh;
    if (fresh < options().strings.stringsAlphaCard) alphabet.insert(fresh);
    return alphabet;
  }

  Word word(Node n)
  {
    Word w = literal(n);
    require(w.size() <= 128);
    d_letters.insert(w.begin(), w.end());
    require(d_letters.size() <= 24);
    return w;
  }

  Pipe pipe(Node n)
  {
    if (n == d_x) return {};
    Pipe p;
    Stage op;
    if (n.getKind() == Kind::STRING_CONCAT)
    {
      bool found = false;
      for (Node child : n)
      {
        if (child.isConst())
        {
          (found ? op.post : op.pre) += word(child);
        }
        else
        {
          require(!found);
          p = pipe(child);
          found = true;
        }
      }
      require(found);
      p.low += op.pre.size() + op.post.size();
      p.high += op.pre.size() + op.post.size();
    }
    else
    {
      op.all = n.getKind() == Kind::STRING_REPLACE_ALL;
      require(op.all || n.getKind() == Kind::STRING_REPLACE);
      p = pipe(n[0]);
      op.pattern = word(n[1]);
      op.replacement = word(n[2]);
      require(!op.pattern.empty());
      int diff = int(op.replacement.size()) - int(op.pattern.size());
      if (op.all && diff) p.bounded = false;
      p.low += std::min(0, diff);
      p.high += std::max(0, diff);
    }
    op.slot = d_init.buffers.size();
    d_init.buffers.emplace_back();
    p.stages.push_back(op);
    return p;
  }

  // Restrict derivatives to a ground fragment without ranges, complement
  // or counted operators. Re-check the form after simplification.
  void validate(Node r)
  {
    if (d_checked.count(r)) return;
    require(d_checked.size() < 1024);
    switch (r.getKind())
    {
      case Kind::STRING_TO_REGEXP: word(r[0]); break;
      case Kind::REGEXP_NONE:
      case Kind::REGEXP_ALLCHAR: break;
      case Kind::REGEXP_CONCAT:
      case Kind::REGEXP_UNION:
      case Kind::REGEXP_INTER:
      case Kind::REGEXP_STAR:
        for (Node t : r) validate(t);
        break;
      default: throw Inconclusive{};
    }
    d_checked.insert(r);
  }

  void compile(Node a, bool required)
  {
    Kind k = a.getKind();
    if (k == Kind::CONST_BOOLEAN) return;
    if (k == Kind::NOT || k == Kind::AND || k == Kind::OR || k == Kind::XOR
        || k == Kind::IMPLIES
        || ((k == Kind::EQUAL || k == Kind::DISTINCT)
            && a[0].getType().isBoolean()))
    {
      require(k != Kind::DISTINCT || a.getNumChildren() == 2);
      for (Node child : a) compile(child, required && k == Kind::AND);
      return;
    }
    if (d_index.count(a)) return;
    require(a.getNumChildren() == 2 && a[0].getType().isString());
    Test t;
    t.atom = a;
    t.required = required && k != Kind::DISTINCT;
    NodeManager* nm = nodeManager();
    Node r;
    if (k == Kind::STRING_IN_REGEXP)
    {
      t.lhs = pipe(a[0]);
      r = rewrite(a[1]);
    }
    else if (k == Kind::STRING_CONTAINS
             || ((k == Kind::STRING_PREFIX || k == Kind::STRING_SUFFIX)
                 && a[0].isConst())
             || ((k == Kind::EQUAL || k == Kind::DISTINCT)
                 && (a[0].isConst() || a[1].isConst())))
    {
      size_t idx = k == Kind::STRING_CONTAINS ? 1 : (a[0].isConst() ? 0 : 1);
      word(a[idx]);
      t.lhs = pipe(a[1 - idx]);
      r = nm->mkNode(Kind::STRING_TO_REGEXP, a[idx]);
      Node any =
          nm->mkNode(Kind::REGEXP_STAR, nm->mkNode(Kind::REGEXP_ALLCHAR));
      if (k == Kind::STRING_CONTAINS || k == Kind::STRING_SUFFIX)
        r = nm->mkNode(Kind::REGEXP_CONCAT, any, r);
      if (k == Kind::STRING_CONTAINS || k == Kind::STRING_PREFIX)
        r = nm->mkNode(Kind::REGEXP_CONCAT, r, any);
    }
    else
    {
      require(k == Kind::EQUAL || k == Kind::DISTINCT
              || k == Kind::STRING_PREFIX || k == Kind::STRING_SUFFIX);
      t.lhs = pipe(a[0]);
      t.rhs = pipe(a[1]);
      int last = 0;
      if (k == Kind::STRING_SUFFIX)
      {
        // A suffix is an equality after removing a prefix of the longer
        // stream. Consider every possible offset, never just one guess.
        require(t.lhs.bounded && t.rhs.bounded);
        last = t.rhs.high - t.lhs.low;
        require(last <= 16);
      }
      t.slot = d_init.delays.size();
      for (int j = 0; j <= last; ++j)
      {
        Delay q;
        q.skip = j;
        d_init.delays.push_back(q);
        ++t.count;
      }
    }
    if (!r.isNull())
    {
      validate(r);
      t.regular = true;
      t.slot = d_init.languages.size();
      d_init.languages.push_back(r);
    }
    d_index[a] = d_tests.size();
    d_tests.push_back(t);
  }

  bool step(State& s, const Word& c, bool first, bool last)
  {
    for (const Test& t : d_tests)
    {
      Word u = t.lhs.feed(c, s.buffers, first, last);
      if (t.regular)
      {
        Node& r = s.languages[t.slot];
        for (char32_t ch : u)
        {
          r = d_re.derivativeSingle(r, String(Word(1, ch)));
          validate(r);
          if (t.required && r.getKind() == Kind::REGEXP_NONE) return false;
        }
      }
      else
      {
        Word v = t.rhs.feed(c, s.buffers, first, last);
        bool live = false;
        for (size_t i = 0; i < t.count; ++i)
        {
          Delay& d = s.delays[t.slot + i];
          d.advance(u, v, t.required && t.atom.getKind() == Kind::EQUAL);
          live |= !d.mismatch;
        }
        if (t.required && !live) return false;
      }
    }
    return true;
  }

  bool accepts(Node n, const State& s)
  {
    Kind k = n.getKind();
    if (k == Kind::CONST_BOOLEAN) return n.getConst<bool>();
    if (k == Kind::NOT) return !accepts(n[0], s);
    if (k == Kind::AND || k == Kind::OR)
    {
      for (Node c : n)
        if (accepts(c, s) == (k == Kind::OR)) return k == Kind::OR;
      return k == Kind::AND;
    }
    if (k == Kind::IMPLIES) return !accepts(n[0], s) || accepts(n[1], s);
    if (n[0].getType().isBoolean())
      return (accepts(n[0], s) == accepts(n[1], s)) == (k == Kind::EQUAL);
    const Test& t = d_tests[d_index.at(n)];
    bool ok = false;
    if (t.regular)
    {
      Node exp;
      int v = d_re.delta(s.languages[t.slot], exp);
      require(v != 0);
      ok = v == 1;
    }
    else
    {
      for (size_t i = 0; i < t.count; ++i)
      {
        const Delay& d = s.delays[t.slot + i];
        ok |= !d.mismatch && !d.skip
              && (d.tail.empty() || (k == Kind::STRING_PREFIX && d.right));
      }
    }
    return k == Kind::DISTINCT ? !ok : ok;
  }

  Node d_x;
  RegExpOpr d_re;
  size_t& d_fuel;
  State d_init;
  std::vector<Test> d_tests;
  std::map<Node, size_t> d_index;
  std::set<Node> d_checked;
  std::set<char32_t> d_letters;
};

// Reject unsupported input before descending into arbitrary expressions.
// Count occurrences, not DAG nodes: no exponential expansion of shared DAGs.
void collect(Node n, std::set<Node>& vars, std::set<Node>& words, size_t& left)
{
  require(left > 0);
  --left;
  if (n.getKind() == Kind::VARIABLE)
  {
    require(n.getType().isString());
    vars.insert(n);
  }
  else if (n.getKind() == Kind::CONST_STRING)
  {
    size_t len = n.getConst<String>().size();
    require(len <= 128);
    if (len > 0 && len <= 16) words.insert(n);
  }
  else
  {
    require(!n.isClosure());
    for (Node c : n) collect(c, vars, words, left);
  }
}

void factors(Node n, std::vector<Node>& parts)
{
  if (n.getKind() == Kind::STRING_CONCAT)
  {
    for (Node c : n) factors(c, parts);
  }
  else
    parts.push_back(n);
}

using Groups = std::map<Node, std::vector<Node>>;

// In the centralizer of a nonempty w, length determines the entire
// string (all words are powers of the primitive root of w). Hence
// equality reduces to equal lengths, and containment and both affix
// predicates reduce to the same length inequality. Compare affine forms
// coefficient-wise, using only non-negativity of the length of each term.
bool lengthEntails(Node relation, std::set<Node>& parts)
{
  Kind k = relation.getKind();
  bool equal = k == Kind::EQUAL || k == Kind::DISTINCT;
  size_t shorter = k == Kind::STRING_CONTAINS ? 1 : 0;
  int fixed = 0;
  std::map<Node, int> delta;
  for (size_t i = 0; i < 2; ++i)
  {
    int sign = i == shorter ? -1 : 1;
    std::vector<Node> factorsOfSide;
    factors(relation[i], factorsOfSide);
    for (Node f : factorsOfSide)
    {
      parts.insert(f);
      if (f.isConst())
        fixed += sign * int(literal(f).size());
      else
        delta[f] += sign;
    }
  }
  auto enough = [equal](int d) { return equal ? d == 0 : d >= 0; };
  if (!enough(fixed)) return false;
  for (const auto& entry : delta)
    if (!enough(entry.second)) return false;
  return true;
}

// The CPC expert signature uses algebraic invariants rather than trusting
// native graph indices. Only export a rule when we can build that invariant.
// Otherwise decline this precheck and leave the query to normal cvc5.
bool periodLanguage(Node r, const Word& w)
{
  Kind k = r.getKind();
  if (k == Kind::STRING_TO_REGEXP)
  {
    Word u = literal(r[0]);
    return u + w == w + u;
  }
  if (k != Kind::REGEXP_STAR && k != Kind::REGEXP_PLUS
      && k != Kind::REGEXP_CONCAT && k != Kind::REGEXP_UNION)
    return false;
  for (Node t : r)
    if (!periodLanguage(t, w)) return false;
  return true;
}

Word image(Node h, Node x, const Word& input)
{
  if (h == x) return input;
  require(h.getKind() == Kind::STRING_REPLACE_ALL);
  Stage stage;
  stage.all = true;
  stage.pattern = literal(h[1]);
  stage.replacement = literal(h[2]);
  require(stage.pattern.size() == 1);
  Word pending;
  return stage.feed(image(h[0], x, input), pending, true, true);
}

// CPC independently constructs the cover from the first output blocks.
// Check whether that coarser invariant suffices before choosing this proof.
bool closedCover(Node x, Node r, Node eq)
{
  if (r.getKind() != Kind::REGEXP_PLUS || r[0].getKind() != Kind::REGEXP_UNION
      || r[0].getNumChildren() > 16)
    return false;
  std::vector<std::pair<Word, Word>> blocks;
  std::vector<Delay> cover;
  for (Node t : r[0])
  {
    if (t.getKind() != Kind::STRING_TO_REGEXP) return false;
    Word a = literal(t[0]);
    Word u = image(eq[0], x, a), v = image(eq[1], x, a);
    blocks.emplace_back(u, v);
    Delay seed;
    seed.advance(u, v, false);
    if (seed.mismatch) continue;
    if (seed.tail.empty()) return false;
    if (seed.tail.find_first_not_of(seed.tail[0]) == Word::npos)
    {
      seed.many = true;
      seed.tail.resize(1);
    }
    cover.push_back(seed);
  }
  for (const auto& seed : cover)
  {
    for (const auto& b : blocks)
    {
      Delay d = seed;
      d.advance(b.first, b.second, seed.many);
      if (d.mismatch) continue;
      if (d.tail.empty()) return false;
      if (std::none_of(cover.begin(), cover.end(), [&](const Delay& c) {
            return c.right == d.right
                   && (c.many
                           ? d.tail.find_first_not_of(c.tail[0]) == Word::npos
                           : !d.many && d.tail == c.tail);
          }))
        return false;
    }
  }
  return true;
}

bool deletionCondition(Node x, Node test)
{
  if (test.getKind() != Kind::DISTINCT || test.getNumChildren() != 2
      || test[0].getKind() != Kind::STRING_SUFFIX)
    return false;
  Node rep = test[0][0], s = test[0][1], other = test[1];
  if (rep.getKind() != Kind::STRING_REPLACE || rep[0] != s) return false;
  Word p = literal(rep[1]), v = literal(rep[2]);
  if (p.empty()) return false;
  if (s == x && p.size() == v.size() && p != v)
    return other.getKind() == Kind::NOT
           && other[0].getKind() == Kind::STRING_CONTAINS && other[0][0] == x
           && other[0][1] == rep[1];
  if (!v.empty() || s.getKind() != Kind::STRING_CONCAT
      || s.getNumChildren() != 2 || s[0] != x || s[1] != rep[1])
    return false;
  std::vector<Node> preds;
  if (other.getKind() == Kind::OR)
    preds.assign(other.begin(), other.end());
  else
    preds.push_back(other);
  size_t k = 0;
  for (size_t off = p.size(); off > 0; --off)
  {
    Word prefix = p.substr(off) + p;
    if (prefix.find(p) != p.size() - off) continue;
    if (k == preds.size() || preds[k].getKind() != Kind::STRING_PREFIX
        || preds[k][1] != s || literal(preds[k][0]) != prefix)
      return false;
    ++k;
  }
  return k == preds.size();
}

bool cpcProduct(Node x, Node goal, const std::vector<Node>& ps)
{
  if (ps.empty()) return false;
  if (!goal.isConst())
  {
    Node l = goal[0], r = goal[1];
    return l.getNumChildren() == 2 && r.getNumChildren() == 2 && l[0] == x
           && l[1] == r[0] && r[1] == x
           && ps[0].getKind() == Kind::STRING_IN_REGEXP && ps[0][0] == x
           && periodLanguage(ps[0][1], literal(l[1]));
  }
  if (deletionCondition(x, ps[0])) return true;
  if (ps.size() < 2) return false;
  Node rel = ps[0], eq = ps[1];
  if (rel.getKind() == Kind::EQUAL) std::swap(rel, eq);
  if (eq.getKind() != Kind::EQUAL || !eq[0].getType().isString()) return false;
  if (rel.getKind() == Kind::STRING_IN_REGEXP && rel[0] == x)
    return closedCover(x, rel[1], eq);
  if (rel.getKind() != Kind::STRING_CONTAINS || rel[0] != x) return false;
  Node h = eq[0];
  Word s = literal(rel[1]), t = literal(eq[1]);
  if ((h.getKind() == Kind::STRING_REPLACE
       || h.getKind() == Kind::STRING_REPLACE_ALL)
      && h[0] == x && h[1] == rel[1] && !s.empty()
      && t.find(literal(h[2])) == Word::npos)
    return true;
  return t.find(image(h, x, s)) == Word::npos;
}

bool cpcPeriodic(Node r)
{
  // The expert signature compares flat multisets without flattening nested
  // concatenations or combining distinct constant fragments.
  for (Node n : r)
  {
    if (n.getKind() != Kind::STRING_CONCAT) return false;
    for (Node t : n)
      if (t.getKind() != Kind::VARIABLE) return false;
  }
  return true;
}

// A false goal is a refutation. A nontrivial goal (used by the period
// rule) is proved by adding its negation to the product, NOT as a premise
// of the proof. A candidate certificate must pass replay before use.
bool proveProduct(Env& env,
                  Node x,
                  const std::vector<Node>& premises,
                  Node goal,
                  size_t& fuel,
                  CDProof* proof)
{
  std::vector<Node> facts = premises;
  if (!goal.isConst()) facts.push_back(goal.notNode());
  std::string table;
  if (!Product(env, x, fuel).empty(facts, proof ? &table : nullptr))
    return false;
  if (proof)
  {
    if (env.getOptions().proof.proofFormatMode == options::ProofFormatMode::CPC)
      require(cpcProduct(x, goal, premises));
    Node cert = env.getNodeManager()->mkConst(String(table));
    std::vector<Node> args{x, goal, cert};
    require(checkResidualProof(env, ProofRule::STRING_RESIDUAL, premises, args)
            == goal);
    require(proof->addStep(goal, ProofRule::STRING_RESIDUAL, premises, args));
  }
  return true;
}

// Certify membership by the same emptiness check on part.w != w.part.
bool periodicConflict(Env& env,
                      Node premise,
                      const Groups& groups,
                      const std::set<Node>& words,
                      size_t& fuel,
                      CDProof* proof)
{
  Node relation = premise.getKind() == Kind::NOT ? premise[0] : premise;
  std::set<Node> parts;
  if (!lengthEntails(relation, parts)) return false;
  NodeManager* nm = env.getNodeManager();
  for (Node w : words)
  {
    bool all = true;
    std::vector<Node> premises{premise};
    for (Node part : parts)
    {
      if (part.isConst())
      {
        Word u = literal(part), v = literal(w);
        if (u + v == v + u) continue;
        all = false;
        break;
      }
      std::set<Node> vars, unused;
      size_t limit = 64;
      collect(part, vars, unused, limit);
      if (vars.size() != 1) return false;
      Node x = *vars.begin();
      std::vector<Node> facts;
      if (groups.count(x)) facts = groups.at(x);
      Node l = nm->mkNode(Kind::STRING_CONCAT, part, w);
      Node r = nm->mkNode(Kind::STRING_CONCAT, w, part);
      Node goal = l.eqNode(r);
      if (!proveProduct(env, x, facts, goal, fuel, proof))
      {
        all = false;
        break;
      }
      premises.push_back(goal);
    }
    if (all)
    {
      if (proof)
      {
        if (env.getOptions().proof.proofFormatMode
            == options::ProofFormatMode::CPC)
          require(cpcPeriodic(relation));
        Node f = nm->mkConst(false);
        require(
            checkResidualProof(env, ProofRule::STRING_PERIODIC, premises, {w})
            == f);
        require(proof->addStep(f, ProofRule::STRING_PERIODIC, premises, {w}));
      }
      return true;
    }
  }
  return false;
}

// Substitute only top-level definitions in the temporary view. Every
// solution satisfies the resulting necessary conditions. Do not use this
// view for model reconstruction or propagate substitutions to the caller.
std::vector<Node> expand(const std::vector<Node>& assertions, CDProof* proof)
{
  std::vector<Node> out = assertions;
  for (size_t i = 0; i < out.size(); ++i)
  {
    Node n = out[i];
    if (n.getKind() != Kind::EQUAL || !n[0].getType().isString()) continue;
    Node x = n[0], t = n[1];
    if (x.getKind() != Kind::VARIABLE) std::swap(x, t);
    if (x.getKind() != Kind::VARIABLE || expr::hasSubterm(t, x)) continue;
    Node definition = x.eqNode(t);
    if (proof && definition != n)
      require(proof->addStep(definition, ProofRule::SYMM, {n}, {}));
    for (Node& f : out)
    {
      Node g = f.substitute(TNode(x), TNode(t));
      if (proof && g != f && f != n)
      {
        Node eq = f.eqNode(g);
        require(proof->addStep(eq, ProofRule::SUBS, {definition}, {f}));
        require(proof->addStep(g, ProofRule::EQ_RESOLVE, {f, eq}, {}));
      }
      f = g;
    }
  }
  return out;
}

bool check(Env& env,
           const std::vector<Node>& assertions,
           size_t& fuel,
           CDProof* proof)
{
  Groups groups;
  std::set<Node> words;
  std::vector<Node> negated;
  size_t left = 256;
  std::set<Node> inputs;
  for (Node fact : assertions) collect(fact, inputs, words, left);
  // Substituting x = "a" into x.y != y.x can turn a flat permutation
  // into a one-variable product without a CPC certificate. First try the
  // smaller proof from the original memberships, without the definition.
  // This also keeps irrelevant assignments out of incremental cores.
  bool hasDefinition = false;
  for (Node fact : assertions)
  {
    if (fact.getKind() == Kind::EQUAL && fact[0].getType().isString())
      hasDefinition = true;
    if (fact.getKind() == Kind::STRING_IN_REGEXP
        && fact[0].getKind() == Kind::VARIABLE
        && RegExpEntail::isConstRegExp(fact[1]))
      groups[fact[0]].push_back(fact);
  }
  if (hasDefinition && groups.size() > 1)
  {
    for (Node fact : assertions)
    {
      bool neg = fact.getKind() == Kind::NOT;
      Node r = neg ? fact[0] : fact;
      if (r.getNumChildren() != 2
          || !(neg ? r.getKind() == Kind::EQUAL : r.getKind() == Kind::DISTINCT)
          || !cpcPeriodic(r))
        continue;
      if (periodicConflict(env, fact, groups, words, fuel, proof)) return true;
    }
  }
  groups.clear();
  left = 512;
  for (Node fact : expand(assertions, proof))
  {
    if (fact.getKind() == Kind::EQUAL && fact[0] == fact[1]) continue;
    std::set<Node> vars;
    collect(fact, vars, words, left);
    Node eq = fact.getKind() == Kind::NOT ? fact[0] : fact;
    Kind k = eq.getKind();
    if (eq.getNumChildren() == 2 && eq[0].getType().isString()
        && ((eq != fact
             && (k == Kind::EQUAL || k == Kind::STRING_CONTAINS
                 || k == Kind::STRING_PREFIX || k == Kind::STRING_SUFFIX))
            || (eq == fact && k == Kind::DISTINCT)))
    {
      negated.push_back(fact);
      if (vars.size() > 1) continue;
    }
    if (vars.size() == 1) groups[*vars.begin()].push_back(fact);
  }
  for (const auto& g : groups)
  {
    if (proveProduct(env,
                     g.first,
                     g.second,
                     env.getNodeManager()->mkConst(false),
                     fuel,
                     proof))
      return true;
  }
  for (Node eq : negated)
  {
    if (periodicConflict(env, eq, groups, words, fuel, proof)) return true;
  }
  return false;
}

}  // namespace

bool residualConflict(Env& env,
                      const std::vector<Node>& assertions,
                      CDProof* proof)
{
  auto& stats = env.getStatisticsRegistry();
  auto edges = stats.registerInt("strings::residualEdges");
  auto conflicts = stats.registerInt("strings::residualConflicts");
  auto fallback = stats.registerInt("strings::residualFallback");
  constexpr size_t budget = 8192;
  size_t fuel = budget;
  bool conflict = false;
  try
  {
    conflict = check(env, assertions, fuel, proof);
  }
  catch (const Inconclusive&)
  {
    ++fallback;
  }
  edges += budget - fuel;
  if (conflict) ++conflicts;
  return conflict;
}

Node checkResidualProof(Env& env,
                        ProofRule id,
                        const std::vector<Node>& children,
                        const std::vector<Node>& args)
{
  NodeManager* nm = env.getNodeManager();
  Node f = nm->mkConst(false);
  try
  {
    std::set<Node> vars, words;
    size_t left = 1024;
    for (Node c : children)
    {
      require(c.getType().isBoolean());
      collect(c, vars, words, left);
    }
    if (id == ProofRule::STRING_RESIDUAL)
    {
      require(args.size() == 3);
      Node x = args[0], goal = args[1];
      require(x.getKind() == Kind::VARIABLE && x.getType().isString());
      require(args[2].getKind() == Kind::CONST_STRING
              && args[2].getConst<String>().size() <= 33280);
      std::vector<Node> facts = children;
      if (goal != f)
      {
        require(goal.getKind() == Kind::EQUAL && goal[0].getType().isString());
        collect(goal, vars, words, left);
        facts.push_back(goal.notNode());
      }
      require(vars.size() == 1 && *vars.begin() == x);
      size_t fuel = 8192;
      require(Product(env, x, fuel).replay(facts, literal(args[2])));
      return goal;
    }
    require(id == ProofRule::STRING_PERIODIC && args.size() == 1
            && !children.empty());
    Node w = args[0];
    Word root = literal(w);
    require(!root.empty() && root.size() <= 16);
    Node p = children.front();
    bool neg = p.getKind() == Kind::NOT;
    Node relation = neg ? p[0] : p;
    Kind k = relation.getKind();
    require(relation.getNumChildren() == 2 && relation[0].getType().isString());
    require(neg ? (k == Kind::EQUAL || k == Kind::STRING_CONTAINS
                   || k == Kind::STRING_PREFIX || k == Kind::STRING_SUFFIX)
                : k == Kind::DISTINCT);
    std::set<Node> parts;
    require(lengthEntails(relation, parts));
    std::set<Node> commutes(children.begin() + 1, children.end());
    for (Node part : parts)
    {
      if (part.isConst())
      {
        Word u = literal(part);
        require(u + root == root + u);
      }
      else
      {
        Node lhs = nm->mkNode(Kind::STRING_CONCAT, part, w);
        Node rhs = nm->mkNode(Kind::STRING_CONCAT, w, part);
        require(commutes.erase(lhs.eqNode(rhs)) == 1);
      }
    }
    require(commutes.empty());
    return f;
  }
  catch (const Inconclusive&)
  {
    return Node::null();
  }
}
}  // namespace cvc5::internal::theory::strings
