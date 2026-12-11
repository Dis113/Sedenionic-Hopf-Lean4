"""Produce a single Lean file from the audited shifted tube sources.

Run from the repository root. The regular Lake targets check the individual
import boundaries. This additional check uses the union of their imports.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path("scripts").resolve()))
import check_chapter20_coverage as coverage

audit = "AuditChapter20ShiftedTubes.lean"
modules = coverage.GROUPS[audit]
names = coverage.AUDIT.findall(coverage.without_comments(Path(audit).read_text()))
expected = [name for m in modules for name in coverage.public_declarations(m)]
if sorted(names) != sorted(expected) or len(set(names)) != len(names) or not names:
    raise ValueError("Incomplete or duplicate selection")

imports = {"Lean.Util.CollectAxioms"}
bodies = {}
for m in modules:
    src = Path("SedenionicHopf", m + ".lean").read_text()
    for dep in re.findall(r"^import ([.\w]+)$", src, re.M):
        local = dep.removeprefix("SedenionicHopf.")
        if local in modules:
            if local not in bodies:
                raise ValueError(f"Dependency {local} must precede {m}")
        else:
            imports.add(dep)
    bodies[m] = re.sub(r"^import [.\w]+\n", "", src, flags=re.M)

for dep in sorted(imports):
    print("import " + dep)
print("set_option Elab.async false")
for m, body in bodies.items():
    print(body)
    print(f'run_cmd Lean.logInfo "{m}"')

print("""open Lean
run_cmd do
  let ns := ("NAMES".splitOn "\\n").toArray.map String.toName
  let env ← getEnv
  unless ns.size == COUNT do throwError "Incorrect number of declarations"
  for n in ns do
    unless (env.checked.get.find? n).isSome do throwError "Missing {n}"
  let (_, s) := ((ns.forM CollectAxioms.collect).run env).run {}
  logInfo m!"{ns.size} shifted tube declarations. Axiom union = {s.axioms}"
  for n in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
""".replace("COUNT", str(len(names))).replace("NAMES", "\n".join(names)))
