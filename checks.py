"""Check the tracked proof sources and the scope of the kernel replay."""
import hashlib
from pathlib import Path
import re
import sys

def require(test, message):
    if not test:
        raise SystemExit(message)

root = Path(__file__).resolve().parent
def read(p):
    return (root / p).read_text(encoding="utf-8")

digests = {}
for line in read("SHA256SUMS").splitlines():
    digest, filename = line.split("  ", 1)
    require(filename not in digests, "Duplicate entry: " + filename)
    digests[filename] = digest
proofs = {p.relative_to(root).as_posix() for p in (root / "Saddle").rglob("*.lean")}
required = proofs | {"Saddle.lean", "Check.lean", "Audit.lean", "ProofPath.lean",
                    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.sh", "checks.py"}
require(set(digests) == required, "Source list differs from SHA256SUMS")
for name, digest in digests.items():
    require(hashlib.sha256((root / name).read_bytes()).hexdigest() == digest,
            "Checksum mismatch: " + name)
modules = {p[:-5].replace("/", ".") for p in proofs}
imports = re.findall(r"^import (Saddle\.[\w.]+)\s*$", read("Saddle.lean"), re.M)
require(modules and sorted(modules) == sorted(imports), "Unexpected root imports")
print(f"Verified {len(digests)} file hashes and {len(modules)} root imports.")
if len(sys.argv) == 3:
    replay = re.findall(r"^replaying (Saddle(?:\.[\w.]+)?)\s*$", read(sys.argv[1]), re.M)
    require(sorted(replay) == sorted(modules | {"Saddle"}), "Incomplete kernel replay")
    paths = re.findall(r"^PASS (Saddle\.[\w.]+)", read(sys.argv[2]), re.M)
    require(len(paths) == len(set(paths)) == 64, "Incomplete or duplicate dependency checks")
    required_paths = {"Saddle.Holder.Raw.original_exists",
                      "Saddle.Holder.scalar_threshold",
                      "Saddle.Holder.Data.stage",
                      "Saddle.Noisy.Draws.of_fresh",
                      "Saddle.Noisy.Run.contraction",
                      "Saddle.Stochastic.solver",
                      "Saddle.Stochastic.theorem54",
                      "Saddle.Holder.theorem54_original",
                      "Saddle.Stochastic.smooth_separation",
                      "Saddle.Stochastic.holder_growth",
                      "Saddle.Stochastic.Sliding.geometric_bound",
                      "Saddle.Stochastic.Sliding.Run.rate",
                      "Saddle.Stochastic.Sliding.arranged_series",
                      "Saddle.Stochastic.Sliding.proposition52",
                      "Saddle.Variance.Method.actual_D1",
                      "Saddle.Hard.Sample.Multi.table_G",
                      "Saddle.Hard.Sample.Multi.squared_f",
                      "Saddle.Hard.Sample.Multi.squared_g",
                      "Saddle.Holder.Data.diameter",
                      "Saddle.Noisy.Fresh.batch",
                      "Saddle.Noisy.Fresh.observed",
                      "Saddle.Holder.theorem54_fresh",
                      "Saddle.Stochastic.Sliding.billed",
                      "Saddle.Stochastic.Sliding.proposition52_fresh",
                      "Saddle.Hard.Sample.Multi.squared_G",
                      "Saddle.Hard.Sample.Multi.remainder_pair",
                      "Saddle.Variance.Method.saddle_D1",
                      "Saddle.PaperCheck.sharp", "Saddle.PaperCheck.sharp_max",
                      "Saddle.PaperCheck.wang_li_lower", "Saddle.PaperCheck.intro_no_root",
                      "Saddle.PaperCheck.ratio_peak", "Saddle.Hard.Rotation.paper_band",
                      "Saddle.Hard.Rotation.layered_tail",
                      "Saddle.Hard.Sample.Multi.price_f_rate", "Saddle.Hard.Sample.Multi.price_g_rate",
                      "Saddle.Hard.Sample.Multi.pure_f_rate", "Saddle.Hard.Sample.Multi.pure_g_rate"}
    require(required_paths <= set(paths), "Missing paper-specific dependency checks")
    print(f"PASS. Replayed {len(replay)} modules and checked {len(paths)} dependency entries.")
elif len(sys.argv) != 1:
    raise SystemExit("Usage: python3 checks.py [replay-log dependency-log]")
