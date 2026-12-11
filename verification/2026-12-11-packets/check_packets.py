"""Replay the packet sources together and check the union of their axioms.

Run this file from the repository root with the imported parent modules built.
The local replay uses a shared Lean environment. The regular CI workflow builds
each module separately and prints the axioms of individual declarations.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path('scripts').resolve()))
import check_chapter20_coverage as cov

audit = Path("AuditChapter20Packet.lean")
modules = cov.GROUPS[audit.name]
names = cov.AUDIT.findall(cov.without_comments(audit.read_text()))
expected = [name for module in modules for name in cov.public_declarations(module)]
if names != expected or len(set(names)) != len(names) or not names:
    raise ValueError("Incomplete or duplicate packet selection")
sources = {}
external = {"Lean.Util.CollectAxioms"}
reachable = {}
for module in modules:
    path = Path("SedenionicHopf") / (module + ".lean")
    lines = path.read_text().splitlines(keepends=True)
    reachable[module] = set()
    while lines and lines[0].startswith("import "):
        target = lines.pop(0).split()[1]
        dep = target.removeprefix("SedenionicHopf.")
        if dep in modules:
            if dep not in sources:
                raise ValueError(f"{dep} must precede {module}")
            reachable[module].add(dep)
            reachable[module].update(reachable[dep])
        else:
            external.add(target)
    sources[module] = "".join(lines)
    if re.search(r"^import ", sources[module], re.M):
        raise ValueError("Unexpected import in " + module)
if not set(modules[:-1]) <= reachable["Chapter20Packet"]:
    raise ValueError("Unreachable packet source")
header = "".join(f"import {m}\n" for m in sorted(external))
program = header + "".join(f"\n-- {n}\n{body}" for n, body in sources.items())
program += r"""
open Lean
run_cmd do
  let ns := ("NAMES".splitOn "\n").toArray.map String.toName
  let env ← getEnv
  unless ns.size == COUNT do throwError "Incorrect number of declarations"
  for n in ns do
    unless (env.checked.get.find? n).isSome do throwError "Missing {n}"
  let (_, s) := ((ns.forM CollectAxioms.collect).run env).run {}
  logInfo m!"{ns.size} packet declarations. Axiom union = {s.axioms}"
  for n in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
""".replace("COUNT", str(len(names))).replace("NAMES", "\n".join(names))
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "PacketReplay.lean"
    path.write_text(program)
    subprocess.run(["lake", "env", "lean", str(path)], check=True)
