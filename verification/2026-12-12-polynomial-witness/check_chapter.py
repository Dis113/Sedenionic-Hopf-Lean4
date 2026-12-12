#!/usr/bin/env python3
"""Replay the combined Chapter 20 axiom and proof dependency check.

After lake build, run python3 verification/2026-12-12-polynomial-witness/check_chapter.py
at the repository root. This test uses the Lean kernel environment and visits
each shared dependency once. The two per-declaration reports remain separate.
"""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def source():
    audits = sorted(ROOT.glob("AuditChapter20*.lean"))
    files = [path.read_text(encoding="utf-8") for path in audits]
    imports = {line for text in files for line in text.splitlines() if line.startswith("import ")}
    names = [name for text in files for name in
             re.findall(r"^\s*#print\s+axioms\s+(\S+)\s*$", text, re.MULTILINE)]
    if not names or len(set(names)) != len(names):
        raise ValueError("Expected a nonempty, duplicate-free list of declarations")
    if not all(re.fullmatch(r"[a-zA-Z0-9._]+", name) for name in names):
        raise ValueError("A declaration name needs explicit escaping")
    prefix = "\n".join(sorted(imports)) + "\n"
    audit = """import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ("NAMES".splitOn " ").map String.toName
  for n in names do
    unless env.contains n do throwError "missing {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"Audited {names.length} distinct declarations. Union of dependencies on axioms: {s.axioms}"
"""
    dependency = (HERE / "ProofDependencies.lean").read_text(encoding="utf-8")
    dependency = dependency[dependency.index("set_option maxHeartbeats"):]
    return prefix + audit.replace("NAMES", " ".join(sorted(names))) + "\n\n" + dependency


def main():
    subprocess.run(["python3", "scripts/check_chapter20_coverage.py"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "ChapterUnion.lean"
        path.write_text(source(), encoding="utf-8")
        subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(path)],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
