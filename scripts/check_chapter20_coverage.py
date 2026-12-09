#!/usr/bin/env python3
"""Check exact public-declaration coverage of the Chapter 20 extension.

Lean's axiom reports are checked separately by check_axioms.py. This gate
ensures that every public definition, instance, lemma and theorem in the
listed extension modules is selected exactly once by the two new audits.
Type abbreviations contain no separate proof and are excluded.
"""

from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "AuditChapter20Fourier.lean": [
        "ExponentialKernel", "FourierPositive", "FourierProjector",
        "FourierScaling", "ProjectiveProjector", "FourierTransfer",
        "GaussianFourierTest", "GaussianSchwartz", "GaussianFourierCertificate",
    ],
    "AuditChapter20Integral.lean": [
        "BallAverages", "BallOverlap", "KernelBallIntegral",
        "GaussianOverlap", "LocalFourierObstruction",
    ],
}


def without_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments, retaining lines."""
    out = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            out.append(source[i])
            if source[i] == "\\" and i + 1 < len(source):
                out.append(source[i + 1])
                i += 2
            else:
                if source[i] == '"':
                    string = False
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end == -1:
                end = len(source)
            out.extend(" " * (end - i))
            i = end
        else:
            string = source[i] == '"'
            out.append(source[i])
            i += 1
    if depth or string:
        raise ValueError("Unclosed comment or string in Lean source")
    return "".join(out)


DECLARATION = re.compile(
    r"^\s*(?:@\[[^\n]*?\]\s+)*(?:(?:noncomputable|protected)\s+)*"
    r"(?:def|theorem|lemma|instance)\s+([A-Za-z_][A-Za-z0-9_']*)", re.M
)
AUDIT = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.M)


def public_declarations(module: str) -> list[str]:
    source = without_comments((ROOT / "SedenionicHopf" / f"{module}.lean").read_text())
    if re.search(r"\b(?:sorry|admit|axiom)\b", source):
        raise ValueError(f"Admission or additional axiom in {module}")
    return [f"SedenionicHopf.{module}.{name}" for name in DECLARATION.findall(source)]


def main() -> None:
    total = 0
    all_names = []
    for audit, modules in GROUPS.items():
        expected = [name for module in modules for name in public_declarations(module)]
        actual = AUDIT.findall(without_comments((ROOT / audit).read_text()))
        if Counter(actual) != Counter(expected) or len(actual) != len(set(actual)):
            missing = list((Counter(expected) - Counter(actual)).elements())
            extra = list((Counter(actual) - Counter(expected)).elements())
            raise SystemExit(f"Coverage mismatch in {audit}: missing={missing}, extra={extra}")
        print(f"{audit}: exactly {len(actual)} public declarations covered")
        total += len(actual)
        all_names.extend(actual)
    if len(all_names) != len(set(all_names)):
        raise SystemExit("Duplicate declaration across Chapter 20 audits")
    print(f"Chapter 20 extension: {total} public declarations across "
          f"{sum(map(len, GROUPS.values()))} modules; no admissions or extra axioms")


if __name__ == "__main__":
    main()
