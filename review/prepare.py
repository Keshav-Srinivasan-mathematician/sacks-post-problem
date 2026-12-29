"""Prepare the optional second check. Run after 'lake build', from the project root.

python review/prepare.py /path/to/lean4lean [path/to/batteries]
Only reads the pinned Git revision. Does not invoke a build or access the network.
"""

import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile

REV = "143d58a3e14e1e5e344fd1a18ee506329b48c307"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / ".lake" / "review"

if len(sys.argv) not in (2, 3):
    sys.exit(__doc__)
batteries = Path(sys.argv[2]) if len(sys.argv) == 3 else ROOT / ".lake" / "packages" / "batteries"
if not (batteries / "Batteries.lean").is_file():
    sys.exit("Build the proof project first or supply the path to Batteries.")
raw = subprocess.check_output([
    "git", "-C", sys.argv[1], "archive", "--format=zip", REV,
    "Main.lean", "Lean4Lean.lean", "Lean4Lean",
])
OUT.mkdir(parents=True, exist_ok=True)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    for file in z.namelist():
        if file.endswith(".lean"):
            z.extract(file, OUT)
shutil.copyfile(ROOT / "lean-toolchain", OUT / "lean-toolchain")
main = (OUT / "Main.lean").read_text(encoding="utf-8")
marker = "open private ImportedModule.mk from Lean.Environment in"
prefix = main[:main.index(marker)]
entry = (HERE / "Entry.lean.in").read_text(encoding="utf-8-sig")
(OUT / "Fresh.lean").write_text(prefix + entry, encoding="utf-8")
(OUT / "lakefile.toml").write_text(f'''name = "lean4lean"
defaultTargets = ["lean4lean", "audit"]

[[require]]
name = "batteries"
path = {json.dumps(batteries.resolve().as_posix(), ensure_ascii=False)}

[[lean_lib]]
name = "Lean4Lean"

[[lean_exe]]
name = "lean4lean"
root = "Main"
supportInterpreter = true

[[lean_exe]]
name = "audit"
root = "Fresh"
supportInterpreter = true
''', encoding="utf-8")
print("Prepared", OUT)

