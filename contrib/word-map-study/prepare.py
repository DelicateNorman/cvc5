"""Prepare an isolated Logos checkout from the pinned source. Run from this directory."""

import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
cvc = here.parents[1]
logos = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
dest.mkdir(parents=True, exist_ok=False)
stage = dest / "logos"
sig = dest / "signature"
shutil.copytree(
    logos, stage, ignore=shutil.ignore_patterns(".lake", "deps", ".git", "build")
)
(stage / "install/deps").symlink_to(logos / "install/deps")
shutil.copytree(cvc / "proofs/eo/cpc", sig)
rule = (sig / "expert/rules/StringMaps.eo").read_text()
(sig / "rules/StringMaps.eo").write_text(
    rule.replace("../../rules/Strings.eo", "Strings.eo")
)
with (sig / "Cpc.eo").open("a") as f:
    f.write('\n(include "rules/StringMaps.eo")\n')
subprocess.run(
    ["bash", "install/install-cpc.sh", "--all", "--signature", str(sig / "Cpc.eo")],
    cwd=stage,
    check=True,
)


# The generated declaration is the contract: never edit the signature to make
# a proof type-check. Only replace the implementation of this one rule.
def declaration(p):
    return p.read_text().split("public theorem ", 1)[1].split("\nby\n", 1)[0]


target = Path("Cpc/Proofs/Rules/Re_map_conflict.lean")
assert declaration(stage / target) == declaration(here / target)
for file in (here / "Cpc/Proofs").rglob("*.lean"):
    rel = file.relative_to(here)
    if rel != target and (stage / rel).exists():
        raise FileExistsError(stage / rel)
    shutil.copy2(file, stage / rel)
print("Installed proof for unmodified generated declaration.")
