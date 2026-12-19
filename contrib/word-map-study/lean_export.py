def listing(items):
    return "[" + ", ".join(items) + "]"


def tuples(ps):
    return listing(f"({a}, {b})" for a, b in ps)


def word(s):
    return listing("true" if c == "1" else "false" for c in s)


def trans(m):
    return (
        "⟨"
        + tuples([(row.get("0", 0), row.get("1", 0)) for row in m["trans"]])
        + ", "
        + listing(map(str, m["accept"]))
        + "⟩"
    )


def relation(m, b):
    def move(i, c):
        return m["trans"][i].get(c, 0)

    s = 0
    for c in b:
        s = move(s, c)
    q = [(s, 0)]
    visited = set(q)
    for i, j in q:
        for c in "01":
            v = move(i, c), move(j, c)
            if v not in visited:
                visited.add(v)
                q.append(v)
    return tuples(q)


def emit(idx, rule):
    p = [tuple("".join(map(chr, s)) for s in tile) for tile in rule["pairs"]]
    assert set("".join(x + y for x, y in p)) <= {"0", "1"}
    r = rule["proof"]
    back = r["backward"]
    l, h = r["machines"]
    literal = listing(f"({word(x)}, {word(y)})" for x, y in p)
    tiles = [(x[::-1], y[::-1]) for x, y in p] if back else p
    sims = listing("(" + relation(l, b) + ", " + relation(h, a) + ")" for a, b in tiles)
    return (
        f"def p{idx} : List Pair := {literal}\n"
        f"def v{idx} : Bool := certify p{idx} {str(back).lower()} {trans(l)} {trans(h)} {sims}\n"
        f"theorem t{idx} : unequal p{idx} := certify_sound (back := {str(back).lower()}) (l := {trans(l)}) (r := {trans(h)}) (sims := {sims}) (show v{idx} = true by decide +kernel)\n"
    )
