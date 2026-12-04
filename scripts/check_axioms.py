"""Check printed axioms, optionally requiring every declaration in an audit source."""
import argparse
from collections import Counter
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("logs", nargs="+", type=Path)
parser.add_argument("--source", type=Path,
                    help="require exactly the declarations printed by this Lean audit")
args = parser.parse_args()
if args.source and len(args.logs) != 1:
    parser.error("--source requires exactly one log")

allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in args.logs:
    content = name.read_text()
    if "sorryAx" in content:
        raise SystemExit(f"{name}: sorryAx detected")
    found = re.findall(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        content,
    )
    if not found:
        raise SystemExit(f"{name}: no axiom audit records")
    for declaration, record in found:
        unexpected = {a.strip() for a in record.split(",") if a.strip()} - allowed
        if unexpected:
            raise SystemExit(f"{name}: {declaration}: unexpected axioms {unexpected}")
    if args.source:
        expected = Counter(re.findall(
            r"^\s*#print\s+axioms\s+(\S+)\s*$", args.source.read_text(), re.MULTILINE
        ))
        actual = Counter(declaration for declaration, _ in found)
        if not expected or actual != expected:
            raise SystemExit(
                f"{name}: audit coverage mismatch; "
                f"missing={dict(expected - actual)}, extra={dict(actual - expected)}"
            )
    print(f"{name}: audited {len(found)} declarations; only standard Lean axioms allowed")
