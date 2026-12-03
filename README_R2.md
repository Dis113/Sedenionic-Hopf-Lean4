# Sedenionic Hopf Geometry v1.8 — Lean 4 / Mathlib, revision 2

**Status: source-level formalization draft, NOT kernel-checked.**

Basis: `Sedenionic_Hopf_Geometry_v1_8.pdf` (version 1.8, 3 December 2026).
This revision retains the previous five modules, and adds a proof-source draft
of the global Hölder estimate and its sharpness, the real secant identity, and
three concrete reduced spectral determinants. It is pinned to Lean 4.19.0 and
Mathlib v4.19.0. No local Lean, Lake or Elan executable was available; network
installation failed because the release host could not be resolved. `verify.sh`
returned 127. No successful Lean build, `.olean` output, or axiom audit is claimed.
The Lean files contain explicit tactic proof bodies rather than admitted lemmas.
They may still contain elaboration, API, or tactic errors.

## New material

| Module | Manuscript reference | Lean statements / intended scope |
|---|---|---|
| `Completion.lean` | Theorem 4.3, upper estimate | Euclidean norms and pair/triple distances in actual coordinates; scalar extraction; the skew diameter inequality; `holder_pair01`, `holder_pair12`, `holder_pair20` with constant 30 and exponent 1/2. |
| `Sharpness.lean` | Theorem 4.3, optimal exponent | Exact rational unit curves, both regular off b=0; polynomial secant identities; no larger real exponent for any marked pair; `local_sharpness` gives arbitrarily close regular data at a collinear critical pole for the pair (0,1). |
| `SpectralBlocks.lean` | (7.1), (7.4), (7.10) and the proof of 7.8 | Actual Mathlib 3×3 and 4×4 determinants M1, M2 and H2; factorizations at balance/collinearity and explicit critical roots; positivity of the shifted cubic given nonnegative coefficients. **Not** the full 16×16 reduction or the full spectrum theorem. |
| `Witness.lean` | (6.13), Theorem 6.9 | Exact evaluation of the real quadratic witness on unit sources, for two and three blocks; nonnegativity and exact zero set. **Not** the complex PSD matrix or the mixed-state face. |
| `check_r2.py` | independent algebraic checks | Exact symbolic calculations of the new rational curves, reduced determinants and diameter identity. The recorded output is `SYMBOLIC_STATUS.txt`. Not a replacement for Lean. |

### Why a different sharpness family?

The published-manuscript example uses square roots. The new proof uses rational
stereographic curves in the quaternionic subalgebra, with imaginary direction
(3e1+4e2)/5. This preserves the source normalization and Euclidean observation
metric. With b real, D1=1+b², D2=25+13b², the exact squared distances are

    pairSq = 384 b^4 (3 b² + 25) / (D1² D2²)
    tripleSq = 192 b² (45 b^4 - 52 b² + 75) / (D1² D2²).

The corresponding normalized limits are 384/25 and 576/25 respectively.
These constants are for the new example, not replacements for the coefficients
of the example printed in the manuscript. Both curves converge in observation
space to the same collinear critical value: the squared triple distances to
that value are 24 b²/D1² and 10200 b²/D2². The Lean draft proves simple
inequalities and uses real powers to exclude all exponents greater than 1/2.

The upper estimate uses a different, elementary proof of the skew-resolvent
bound: if aD + J(D−Y) = aR, with a nonzero and J skew, then
(D−R)·(D−Y)=0. Thus D belongs to the sphere with diameter R,Y, giving
|D| ≤ |R|+|Y|. This avoids formalizing matrix inversion at this stage.

## Previous modules retained

| Module | Manuscript reference | Lean statements / intended scope |
|---|---|---|
| `Octonion.lean` | (2.1)–(2.2) | Explicit seven real coordinates; alternating cross product, orthogonality, norm identity, double cross identity. |
| `Core.lean` | (2.3)–(2.10), (3.1), Theorem 4.1 | Concrete Hopf maps, Brown rotation on the imaginary pair, Fourier relation, normalization, all three choices of two blocks determine the same fibers as the triple, single-block counterexample; antipodal regular fiber. |
| `Fibers.lean` | Theorem 3.1 | Necessary and sufficient algebraic equations for the noncollinear and collinear critical fibers (including the endpoint with a zero first component). |
| `Gaps.lean` | (7.11)–(7.12) | Factorization and one-sided normalized limits of the scalar critical gap expressions, 3/4 and 3/2. |
| `PairPolynomial.lean` | (7.18), (7.21) | Three shifted polynomial coefficient identities and scalar positivity certificate. |

The main exact two-block statement is `pair01_complete`, with `pair12_complete`
and `pair20_complete` obtained by the cyclic coordinate rotation. `SameTriple s s'`
is equivalent to `F s = F s'` via `sameTriple_iff_F`. The regular fiber theorem
does not require the unit constraints, whereas the singular fiber theorems use
`IsUnitSource` explicitly.

## Still outstanding

* Successful elaboration of every module and inspection of all transitive axioms.
* The full sedenion multiplication and proof that the coordinate rotation is
  an automorphism of it; the sphere isometries of singular fibers and the
  differential ranks 15, 10, 9; the exact semialgebraic image theorem 4.2.
* The complete 16×16 witness matrices, orthogonal spectral reductions and
  eigenvalue multiplicities in Section 7; positive-gap identification; the
  sharp fixed-A spectral bounds (in particular the full statement of 7.8).
* The full complex density-operator and tomography results in Section 6;
  sharp finite-distance inequalities to the actual fiber, rather than only
  the secant equality; the statistical verification results in Section 8.
* Topology, K-theory, bundle connections and the multiplication/qutrit results
  in Sections 9–11. The local Lipschitz bound on A≥a>0 in Theorem 4.3 has not
  been separately stated (the quantitative estimate `p_bound_large` is included).

Neither this source draft nor the symbolic checks establish priority, peer
review, or the physical vacuum hypothesis. Do not describe the manuscript as
Lean-verified before successful kernel checking.

## Verification

Install Lean with Elan (https://lean-lang.org/install/), unpack the archive,
enter its root, and run (network needed for dependencies and cache):

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

Alternatively run `./verify.sh` on Linux/macOS, or the commands above in a
terminal on Windows. The script prints build diagnostics and the axiom report.
`Audit.lean` checks the main declarations (including all newly added central
claims); it should report no `sorryAx` or project-specific postulated axioms.
Lean/Mathlib's standard foundations may appear. Save the exact Lean version,
Mathlib revision, build logs, and axiom reports along with the manuscript.
The file `CHECK_STATUS.txt` records the actual unsuccessful local invocation.

To repeat the independent symbolic checks (requires Python and SymPy):

```sh
python check_r2.py
```

Suggested compilation order: Octonion → Core → Fibers / Gaps / PairPolynomial
→ Completion → Sharpness / SpectralBlocks / Witness → Audit. Fix elaboration
errors before expanding to the 16-dimensional spectral and topological proofs.
