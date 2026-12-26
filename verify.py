"""Verify every named theorem with the pinned Lean compiler and no external libraries."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent / "formal"
with tempfile.TemporaryDirectory() as build:
    for module in ("BeyondBayesian", "Timing", "Intervention"):
        source = (root / (module + ".lean")).read_text()
        names = set(re.findall(r"^theorem (\w+)", source, re.M))
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
            raise SystemExit("Unexpected proof escape in " + module)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o",
                                 str(Path(build) / (module + ".olean")), module + ".lean"],
                                cwd=root, env=dict(os.environ, LEAN_PATH=build),
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        verified = set()
        for line in re.sub(r",\s+", ", ", result.stdout).splitlines():
            m = re.fullmatch(r"'(\w+)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", line)
            if not m or m[1] != module:
                raise SystemExit("Unexpected compiler output: " + line)
            if m[3] and set(m[3].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(line)
            verified.add(m[2])
        if not names or names != verified:
            raise SystemExit(str(names ^ verified))
        print(module, len(verified), "theorems verified")
