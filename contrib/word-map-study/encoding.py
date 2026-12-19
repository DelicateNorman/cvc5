import ast
import hashlib
import itertools
from pathlib import Path as P

source = P("komm-properties.py.txt").read_bytes()
if (
    hashlib.sha256(source).hexdigest()
    != "746cd85106430d30484c53ad51b1eb9457a22886831a2b136950a7805ba455bf"
):
    raise ValueError("Wrong revision of the komm test data")
code = ast.parse(source)
items = next(
    x.value.elts
    for x in code.body
    if isinstance(x, ast.Assign) and x.targets[0].id == "test_cases"
)


def reduce(words):
    # A shared terminator for each distinct binary code. Encode the
    # separator by 0; all other tokens are unary with at least one 1.
    digits = sorted(set(itertools.chain.from_iterable(words)))
    encode = {a: "1" * (i + 1) + "0" for i, a in enumerate(digits)}
    start = "1" * (len(digits) + 1)

    def L(w):
        return "".join("0" + encode[c] for c in w)

    def R(w):
        return "".join(encode[c] + "0" for c in w)

    pairs = [("0", "")]
    for w in words:
        pairs.extend([(L(w), ""), ("", R(w))])
    for x, y in itertools.combinations(words, 2):
        if len(x) > len(y):
            x, y = y, x
        if y[: len(x)] == x:
            pairs.append((start, start + "0" + R(y[len(x) :])))
    return list(dict.fromkeys(pairs))


def smt(pairs):
    letters = "abcdefghijklmnop"
    assert len(pairs) <= 16

    def image(k):
        s = "x"
        for tag, t in zip(letters, pairs):
            s = f'(str.replace_all {s} "{tag}" "{t[k]}")'
        return s

    re = " ".join(f'(str.to_re "{a}")' for a in letters[: len(pairs)])
    lang = f"(re.union {re})" if len(pairs) > 1 else re
    return f"(set-logic QF_S)\n(declare-const x String)\n(assert (str.in_re x (re.+ {lang})))\n(assert (= {image(0)} {image(1)}))\n(check-sat)\n"


if __name__ == "__main__":
    for i, node in enumerate(items):
        words = [w for w in ast.literal_eval(node)["words"] if w]
        expected = smt(reduce(words))
        assert P(f"coding/c{i}.smt2").read_text().split("\n", 1)[1] == expected
    print("Reconstructed", len(items), "inputs")
