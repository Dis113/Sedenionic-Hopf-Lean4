"""Independent integer checks of the explicit Lean multiplication matrix.

Cayley--Dickson multiplication is reconstructed recursively, without using
the seven-dimensional cross-product table or the associator matrix formula.
This supplements, and does not replace, Lean's proof and axiom audit.
"""
import ast
from hashlib import sha256
from pathlib import Path
import re


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def conj(x):
    return (x[0],) + tuple(-a for a in x[1:])


def mul(x, y):
    if len(x) == 1:
        return (x[0] * y[0],)
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return sub(mul(a, c), mul(conj(d), b)) + add(mul(d, a), mul(b, conj(c)))


def basis(n, i):
    return tuple(int(i == j) for j in range(n))


def cd_coordinates(s):
    return (s[0],) + s[2:9] + (s[1],) + s[9:16]


def source_coordinates(x):
    return (x[0], x[8]) + x[1:8] + x[9:16]


FIELDS = {"s.a": 0, "s.b": 1}
FIELDS.update({f"s.u.x{i + 1}": i + 2 for i in range(7)})
FIELDS.update({f"s.v.x{i + 1}": i + 9 for i in range(7)})


def coefficient(node, s):
    """Interpret only integer constants, coordinate fields, and unary minus."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -coefficient(node.operand, s)
    if isinstance(node, ast.Attribute):
        field = ast.unparse(node)
        if field in FIELDS:
            return s[FIELDS[field]]
    raise ValueError(f"Unsupported matrix entry: {ast.dump(node)}")


def main():
    root = Path(__file__).resolve().parent.parent
    path = root / "SedenionicHopf/MultiplicationGram.lean"
    source = path.read_text()
    match = re.search(r"def leftMul .*?: Mat16 :=\s*!!\[(.*?)\]\n", source, re.S)
    if match is None:
        raise ValueError("Explicit leftMul matrix not found")
    rows = [[ast.parse(entry.strip(), mode="eval").body for entry in row.split(",")]
            for row in match.group(1).split(";")]
    assert len(rows) == 16 and all(len(row) == 16 for row in rows)

    def matrix(s):
        return [[coefficient(entry, s) for entry in row] for row in rows]

    action_entries = 0
    for i in range(16):
        s = basis(16, i)
        actual = matrix(s)
        for j in range(16):
            expected = source_coordinates(mul(cd_coordinates(s), cd_coordinates(basis(16, j))))
            for k in range(16):
                assert actual[k][j] == expected[k], ("left action", i, j, k)
                action_entries += 1

    gram_entries = 0
    for a in range(16):
        for b in range(a, 16):
            s = add(basis(16, a), basis(16, b))
            left = matrix(s)
            norm_sq = sum(x * x for x in s)
            expected = [[norm_sq * int(i == j) for j in range(16)] for i in range(16)]
            u, v = (0,) + s[2:9], (0,) + s[9:16]
            for j in range(7):
                x = basis(8, j + 1)
                associator = sub(mul(mul(u, x), v), mul(u, mul(x, v)))
                assert associator[0] == 0
                for i in range(7):
                    expected[i + 2][j + 9] += associator[i + 1]
                    expected[i + 9][j + 2] -= associator[i + 1]
            for i in range(16):
                for j in range(16):
                    actual = sum(left[k][i] * left[k][j] for k in range(16))
                    assert actual == expected[i][j], ("Gram", a, b, i, j, actual, expected[i][j])
                    gram_entries += 1

    print(f"source SHA-256: {sha256(path.read_bytes()).hexdigest()}")
    print(f"PASS: {action_entries} exact integer left-action entries")
    print(f"PASS: {gram_entries} exact integer Gram entries at 136 quadratic interpolation points")
    print("Independent recursive algebra check; not a Lean proof certificate.")


if __name__ == "__main__":
    main()
