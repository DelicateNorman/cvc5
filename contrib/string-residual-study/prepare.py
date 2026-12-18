"""Prepare an isolated Logos checkout from the pinned source. Run from this directory."""
import hashlib, json, shutil, subprocess, sys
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
rule = (sig / "expert/rules/StringResidual.eo").read_text()
(sig / "rules/StringResidual.eo").write_text(rule.replace("../../rules/Strings.eo", "Strings.eo"))
with (sig / "Cpc.eo").open("a") as f:
    f.write('\n(include "rules/StringResidual.eo")\n')
subprocess.run(["bash", "install/install-cpc.sh", "--all", "--signature", str(sig / "Cpc.eo")],
               cwd=stage, check=True)
manifest = json.loads((here / "manifest.json").read_text())
for name in manifest["edited"] + manifest["new"]:
    target = stage / name
    target.parent.mkdir(parents=True, exist_ok=True)
    if name in manifest["new"] and target.exists():
        raise ValueError("unexpected existing support module: " + name)
    shutil.copyfile(here / name, target)
for name, expected in manifest["hashes"].items():
    if hashlib.sha256((stage / name).read_bytes()).hexdigest() != expected:
        raise ValueError("unexpected file digest: " + name)
print("Prepared", stage)
