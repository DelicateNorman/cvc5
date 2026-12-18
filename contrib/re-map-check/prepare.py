"""Prepare an isolated Logos checkout from the pinned source. Run from this directory."""
import shutil, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent
cvc = here.parents[1]
logos = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
dest.mkdir(parents=True, exist_ok=False)
stage = dest / "logos"
sig = dest / "signature"
shutil.copytree(logos, stage, ignore=shutil.ignore_patterns(".lake", "deps", ".git", "build"))
(stage / "install/deps").symlink_to(logos / "install/deps")
shutil.copytree(cvc / "proofs/eo/cpc", sig)
rule = (sig / "expert/rules/StringMaps.eo").read_text()
(sig / "rules/StringMaps.eo").write_text(rule.replace("../../rules/Strings.eo", "Strings.eo"))
with (sig / "Cpc.eo").open("a") as f:
    f.write('\n(include "rules/StringMaps.eo")\n')
subprocess.run(["bash", "install/install-cpc.sh", "--all", "--signature", str(sig / "Cpc.eo")],
               cwd=stage, check=True)

rule_file = Path("Cpc/Proofs/Rules/Re_map_conflict.lean")
support = Path("Cpc/Proofs/RuleSupport/ReMapConflict.lean")


def statement(text):
    return text.split("public theorem ", 1)[1].split("\nby\n", 1)[0]


if statement((stage / rule_file).read_text()) != statement((here / rule_file).read_text()):
    raise ValueError("The generated statement changed")
if (stage / support).exists():
    raise ValueError("Unexpected existing support module")
for name in (support, rule_file):
    shutil.copyfile(here / name, stage / name)
print("Prepared", stage)
