"""Read the machines from actual CPC, check the original codebooks in Lean."""

import re

from encoding import *
from lean_export import emit, word

dest = P("lean-cases")
dest.mkdir(exist_ok=True)
for p in sorted(P("codeproofs/ref").glob("c*.cpc")):
    idx = int(p.stem[1:])
    src = ast.literal_eval(items[idx])
    words = [w for w in src["words"] if w]
    start = "1" * (1 + len(set(itertools.chain.from_iterable(words))))
    pairs = reduce(words)
    text = p.read_text()
    assert ":rule symm " in text
    args = text.rsplit(":args (", 1)[1]
    pivot, keys, a, b, f, c, d, g = re.findall('"([^"]*)"', args)[:8]
    assert pivot == "1"

    def machine(x, y, t):
        return {
            "accept": [keys.index(i) for i in t],
            "trans": [
                {"0": keys.index(i), "1": keys.index(j)}
                for i, j in zip(x, y, strict=True)
            ],
        }

    # The CPC step uses the symmetric equality, so swap machines back.
    # Synchronized relations are recomputed and checked in the kernel.
    rule = {
        "pairs": [[list(w.encode()) for w in pair] for pair in pairs],
        "proof": {
            "backward": args.startswith("true"),
            "machines": [machine(c, d, g), machine(a, b, f)],
        },
    }
    header = "import Decoding\nopen Decoding Residual\nset_option maxRecDepth 18000\nset_option maxHeartbeats 50000000\n"
    C = str([list(w) for w in words])
    body = (
        emit(idx, rule)
        + f"""
def book{idx} (i : Fin {len(words)}) : Symbols := ({C} : List Symbols).get i
theorem uniquely_decodable_{idx} : Unique book{idx} :=
  transfer book{idx} (mark:={word(start)})
    (p:=p{idx}) (by decide +kernel) t{idx}
#print axioms uniquely_decodable_{idx}
"""
    )
    (dest / f"Book{idx}.lean").write_text(header + body)
