"""Audit only the explicitly printed declarations; reject unexpected axioms."""
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in sys.argv[1:]:
    content = Path(name).read_text()
    if "sorryAx" in content:
        raise SystemExit(f"{name}: sorryAx detected")
    found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", content)
    axiom_free = content.count("does not depend on any axioms")
    if not found and not axiom_free:
        raise SystemExit(f"{name}: no axiom audit records")
    for record in found:
        unexpected = {a.strip() for a in record.split(",") if a.strip()} - allowed
        if unexpected:
            raise SystemExit(f"{name}: unexpected axioms {unexpected}")
    print(f"{name}: audited {len(found)+axiom_free} declarations; only standard Lean axioms allowed")
