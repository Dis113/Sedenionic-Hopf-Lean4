"""Check the union of axioms for the exact Chapter 20 selection.

Run from the repository root after the chapter modules have been built.
Lean traverses dependencies with a single visited set. The individual
#print axioms audits give the per-declaration logs separately.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path("scripts").resolve()))
import check_chapter20_coverage as coverage

modules = [m for group in coverage.GROUPS.values() for m in group]
names = [name for audit in coverage.GROUPS
         for name in coverage.AUDIT.findall(coverage.without_comments(Path(audit).read_text()))]
expected = [name for module in modules for name in coverage.public_declarations(module)]
if sorted(names) != sorted(expected) or len(set(names)) != len(names) or not names:
    raise ValueError("Incomplete or duplicate audit selection")
source = "".join(f"import SedenionicHopf.{module}\n" for module in modules)
source += """import Lean.Util.CollectAxioms
open Lean
run_cmd do
  let ns := ("NAMES".splitOn "\\n").toArray.map String.toName
  let env ← getEnv
  unless ns.size == COUNT do throwError "Incorrect number of declarations"
  for n in ns do
    unless (env.checked.get.find? n).isSome do throwError "Missing {n}"
  let (_, s) := ((ns.forM CollectAxioms.collect).run env).run {}
  logInfo m!"{ns.size} Chapter 20 declarations. Axiom union = {s.axioms}"
  for n in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
""".replace("COUNT", str(len(names))).replace("NAMES", "\n".join(names))
with tempfile.TemporaryDirectory() as work:
    lean = Path(work) / "Joint.lean"
    lean.write_text(source)
    subprocess.run(["lake", "env", "lean", str(lean)], check=True)
