# Sedenionic Hopf Geometry — formalization

[![Lean 4 verification](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml/badge.svg)](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/workflows/lean.yml)

**Revision 3.1: first CI build exposed errors in Gaps, Completion and MatrixWitness; corrected sources are being tested.** The first build successfully compiled Octonion, Core, Fibers and PairPolynomial. Those modules cover the algebraic core, not the topological or differential claims. The independent CoreAudit step checks selected declarations before the full build. The compiler smoke test is not a certificate of any manuscript theorem. A passing build and axiom audit must be inspected for the exact commit. The repository currently contains the Lean sources and CI, not the independent Python generation/check scripts referred to in the original revision notes below.

# Sedenionic Hopf Geometry v1.8 — Lean 4 / Mathlib, revision 3

**Status: proof-source draft, not kernel-checked.**

Basis: `Sedenionic_Hopf_Geometry_v1_8.pdf`, version 1.8 (3 December 2026).
This revision retains revision 2 and builds the actual 16×16 real witnesses,
their complex positive-semidefinite representations, and full characteristic
polynomials on two normal forms. It is pinned to Lean 4.19.0 and Mathlib v4.19.0.
All statements below describe source code and intended proofs; they do not
assert successful Lean elaboration. `verify.sh` was actually run and exited 127
because Lake/Lean was unavailable. The release host could not be resolved in
this environment. No `.olean` output, successful build, or axiom audit is claimed.

## New modules

| Module | Manuscript reference | Exact scope of draft statements |
|---|---|---|
| `MatrixWitness.lean` | (6.1), (6.3)–(6.4) | Explicit Γ, Brown rotation, K0/K1/K2 and W2/W3 matrices; Γ²=\|n\|²I, symmetry, trace, K involutions on unit sources; complex PSD via factorization of I−K; real quadratic evaluation. |
| `MatrixBridge.lean` | (6.13) | Exact two- and three-block secant identities in terms of actual matrices, and real unit-source zero set. |
| `MatrixSpectra.lean` | (7.7), (7.10) | General critical matrix entries for A=0; full determinants **on z=k e3**, with arbitrary d, ξ and including k=0. All blocks obtained by an explicit permutation of the 16 coordinates. |
| `TripleNormalForm.lean` | (7.1)–(7.2) | Full determinant of W3/3 on s=(a+b e1,c e2), a²+b²+c²=1, including degenerate endpoints. Explicit permutation and determinant calculations. |
| `CriticalGap.lean` | (7.6), (7.10)–(7.12) | Full factors of W2, W3; least positive characteristic root and endpoint rank-jump factors on z=k e3. `axis_least_positive_roots` connects those roots to the scalar gap limits of revision 2. |

Coordinate order throughout is (alpha,beta,u1,...,u7,v1,...,v7). The change
from the manuscript's octonion-pair order is just a fixed permutation. Matrices
are built directly, not declared as axioms having the desired spectrum.
The real characteristic determinant is `cdet M x = det(x I - M)`; real symmetric
matrices have real spectrum. `LeastPositiveRoot` uses the full characteristic
determinant, not a separately assumed eigenvalue expression. Multiplicities in
this revision are represented by polynomial factors, not yet by a formal
identification with Mathlib's eigenspace dimensions.

### Critical slice

For A=0, z=k e3, d²+ξ²+k²=1, let r²=d²+ξ², 0≤r≤1. For the half-pair
H2=(K0+K1)/2 and the third-triple H3=(K0+K1+K2)/3 the characteristic determinants are

    det(xI-H2) = (x²-1)^6 [x^4-(3r²+2)x²/4+(3r²-1)²/16]
    det(xI-H3) = (x²-1)^6 x² (x²-r²).

For r<1 the least positive roots of the W2 and W3 characteristic determinants
are 2-(3r+sqrt(4-3r²))/2 and 3(1-r). On k=0 the characteristic factors are
x^7(x-4)^7(x-1)(x-3) and x^7(x-6)^7(x-3)^2, with least positive roots 1 and 3.
Do not confuse the one-sided limits of the closing eigenvalue with the positive
gap at the endpoint. The earlier scalar limits are 3/4 after dividing the
pair closing gap by k^4 and 3/2 after dividing the triple closing gap by k².

### Canonical triple

For s=(a+b e1,c e2) of unit norm, write A=a² and r²=(b²-c²)². With
P=(x-2+A)(x²-(1+2A)x+2A²)-2Ar², the full factorization is

    det(xI-W3/3) = x(x-1)(x-A)^4(x-2+A)^5((x-1)^2-r²) P.

The coordinate reduction from an arbitrary s to this family, preserving the
spectrum, is **not** proved in Lean here. Likewise the aligned critical
slice is not yet a proof for all directions of z. Both limitations are
explicit in the theorem statements. The general marked-pair formula (7.17)
and sharp optimal bound (7.19)–(7.21) are not completed by these new modules.

## Independent exact symbolic checks

`check_r3.py` constructs the Cayley–Dickson signs independently by recursion,
constructs the actual matrices, detects connected matrix blocks, calculates
full characteristic determinants by block multiplication, and reduces polynomial
residuals modulo the relevant normalization relation. Fourteen `PASS` lines
were obtained, recorded in `SYMBOLIC_STATUS_R3.txt`. These cover Clifford
symmetry and square, Brown orthogonality and order three, general critical
triple entries, full critical determinants and W scaling, endpoint factors,
quartic roots, full canonical triple determinant and quadratic evaluation.
The eleven earlier exact checks also passed on rerun (`SYMBOLIC_STATUS_R2_RERUN.txt`).
These are algebraic checks, not Lean proof certificates. `make_matrix_sources.py`
generates the three matrix modules and their explicit polynomial residual
certificates; reproducibility was checked by comparing SHA-256 hashes before
and after regeneration. SymPy is a build-time aid for this generation and the
checks; it is not an axiom or tactic imported into the Lean files.

## Earlier work retained

Revision 2 includes explicit seven-dimensional cross products; pair/triple
fiber equivalence; algebraic regular and singular fiber descriptions; global
Hölder bound and sharpness with rational curves; scalar critical gap limits;
shifted pair polynomial coefficients; real secant identities. See `README_R2.md`
for details and caveats. Some old limitations in that README are addressed by
revision 3, but none of the modules have yet been compiled in this environment.

## Outstanding

* Successful elaboration of every module, including imported revision-2 code,
  and inspection of all transitive axioms. Tactic/API corrections may be needed.
* Full arbitrary-orientation spectral reduction, all regular marked-pair
  spectra, and the sharp fixed-A bounds; differential ranks 15,10,9 and
  identification of the characteristic multiplicities with actual eigenspaces.
* Full complex density-operator face, distance-to-fiber inequalities, optimal
  verification protocols, topology, K-theory, bundle connections and qutrit
  reduction. The PSD statements do not by themselves prove these.

## Verification

Install Lean with Elan (https://lean-lang.org/install/), unpack the archive,
enter its root and run (network needed for dependencies and cache):

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

Alternatively run `./verify.sh` on Linux/macOS. Inspect `build.log` and
`axioms.log`; a successful build must report no `sorryAx` or project-specific
postulated axioms in the audited declarations. Standard Lean foundations may
appear. Save the exact toolchain, Mathlib revision and logs. A source scan for
admissions is not a substitute for checking the elaborated declarations.

To repeat the independent symbolic checks (Python with SymPy):

```sh
python check_r2.py
python check_r3.py
```

Neither this source draft nor symbolic checks establish priority, peer review,
or the physical vacuum hypothesis. Do not describe the manuscript as
Lean-verified before successful kernel checking.

## GitHub Actions (CI-ready packaging)

The included `.github/workflows/lean.yml` installs the pinned Lean toolchain,
fetches Mathlib, builds the project and runs the existing selected-theorem
axiom audit. It uploads available diagnostic logs even on failure. Push the
contents of this archive (including the hidden `.github` directory) into a
private GitHub repository with Actions enabled. The workflow also has a
manual `workflow_dispatch` trigger. The workflow has not yet been executed;
CI packaging does not imply that Lean accepts the proofs. The existing
`Audit.lean` checks selected main declarations, not every declaration in the
project. Inspect unexpected axioms in the resulting logs separately.

## Revision 3.2 — exact image equations

The new ImageEquations module formalizes the proposed proof of Proposition 4.2: both necessity and sufficiency, with explicit real source constructions in the regular and critical cases. It is included in a separate pre-full-build check. Its verification status is pending CI; it is not asserted to be certified before the build and axiom audit succeed.

## Revision 3.3 — directional kernels

Proposition 4.2 (ImageEquations) passed its independent Lean build and six-declaration axiom audit in run 47128556900. The new DirectionalKernel module gives the explicit first-order Fourier variation and proposes proofs of its zero-set classification for every real source stratum. It also proves exact polarization and equivalence of the marked pairs at the level of zero directions. Its build and audit are pending. Full differential identification and finrank statements still require separate proofs.

## Revision 3.4 — compiler-driven repair

The completed runs 47125012292 and 47130353247 confirmed the successful 15- and 6-declaration core/image audits. Run 47125012292 also compiled Gaps, Completion (global Hölder upper bounds), SpectralBlocks, Witness, MatrixWitness and MatrixBridge. It exposed elaboration errors in Sharpness and MatrixSpectra; run 47130353247 exposed one proof simplification error in the critical endpoint of DirectionalKernel. This revision repairs those reported errors and separates the stability, witness and spectral axiom checks so that a failure in one module does not prevent independent verification of other modules. New checks are not claimed to have passed until CI reports success.

## Revision 3.5 — tangent rank

The new JacobianRank module bundles the explicit Fourier first variation as a real linear map. It constructs linear equivalences of its kernels to the zero subspace, a codimension-two subspace of the seven imaginary coordinates, or a codimension-one subspace, including the collinear endpoint. It proposes the resulting ranks 15, 10 and 9 on the tangent hyperplane. This code is pending CI. Analytic identification with the Fréchet derivative and passage to the original marked observation coordinates remain separate obligations; no rank claim is made solely from the kernel parametrization.

## Revision 3.6 — audited ranks and witness, final compiler repairs

Completed run [47161076018](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47161076018) confirmed 53 audited declarations across the core (15), image equations (6), witness (11), directional kernel (11), and tangent Jacobian rank (10). Only standard Lean axioms were reported. It also compiled MatrixSpectra, TripleNormalForm, Gaps and Completion. It failed in Sharpness (one remaining real-power notation/coercion mismatch) and CriticalGap (two deep-recursion errors in determinant rescaling plus an endpoint simplification). This revision addresses these errors; the full build remains pending until CI confirms it. These ranks concern the bundled first variation on the tangent hyperplane; the analytic link to the original observations is still a separate task.

## Revision 3.7 — analytic derivative and original marked coordinates

AnalyticDerivative proposes the proof that the bundled first variation is the Fréchet derivative of the explicit quadratic Fourier observation map. It also constructs the three marked blocks and all pairs as linear readouts of Fourier coordinates and uses exact polarization to transfer their kernel and rank, while identifying the tangent hyperplane as the kernel of the actual source norm derivative. This module has its own CI audit. It is not marked verified until the corresponding job succeeds.

## Revision 3.8 — entire singular unit-sphere fibers

FiberPlanes constructs explicit linear subspaces of the 16-dimensional real coordinate space whose entire sum-of-squares unit spheres equal the marked fibers. The proposed proofs derive dimensions six and seven by rank-nullity and injective linear parameterization. The module is pending CI; projective quotients and global topology remain separate. See VERIFICATION.md for the precise distinction between checked results and submitted proof sources.

## Revision 3.9 — stability and fiber-plane verification confirmed

Run [47241685223](https://github.com/Dis113/Sedenionic-Hopf-Lean4/actions/runs/47241685223) passed the complete stability audit (14 declarations) and fiber-plane audit (9), in addition to the prior 53 declarations. The total checked set is now 76. The analytic and spectral integration jobs still failed. This revision addresses the determinant-rescaling stack overflow by abstracting the matrix index type, and addresses the nested-product typeclass budget in AnalyticDerivative. The repairs require CI verification. See [VERIFICATION.md](VERIFICATION.md).

## Revision 3.10 — complex density support

The new QuantumSupport module proposes the exact compatibility/support proof for arbitrary complex positive trace-one matrices and any subset of the marked blocks. It proves the abstract trace-saturation lemma from PSD factorization, polarizes the actual Clifford square to obtain anticommutators, and uses these to characterize range inclusion in the witness kernel. Matching all real linear directions is the current formulation; equivalence to the finite coordinate list and complex/affine dimensions are still obligations. The new proof source is pending CI.

## Revision 3.11 — analytic rank audit passed

The 16-declaration analytic audit in run 47257399941 passed, bringing the selected audited set to 92 declarations. The rank statements are now proved for the Fréchet derivative of the original marked observation maps restricted to the norm-derivative tangent hyperplane, not just for a formal variation. QuantumSupport had three proof elaboration errors, now repaired subject to CI. See VERIFICATION.md for the exact coverage.

## Revision 3.12 — finite measurements and Clifford compression

FiniteMeasurements proposes the equivalence between the nine coordinate observables per selected block and the all-directions formulation of QuantumSupport, and the explicit compression identity (6.7) with the actual projector. The new module and the support repairs require CI verification; face dimensions and uniqueness remain separate obligations.

## Revision 3.13 — real and complex witness kernels

WitnessKernels proposes the proof that the real witness kernel unit spheres equal the already verified fibers, that the pair and triple kernels coincide, and that real and imaginary parts identify the complex kernel with two real copies of the real kernel. The submitted proof derives complex dimensions 1, 6, 7 rather than assuming them. All new declarations are pending CI; affine dimensions of density faces remain separate.

## Revision 3.14 — metric–witness identity

MetricWitness proposes a direct proof of Lemma 6.1 using the exact plus/minus quadratic Hopf norm identity. It identifies the coordinate squared pullback metric of the actual tangent Fréchet derivative with twice the matrix witness quadratic form for all three observations and each pair. The new proof source is pending CI.

## Revision 3.15 — multiplication Gram reconstruction

MultiplicationGram proposes a concrete proof of the actual Cayley–Dickson left multiplication action, the complete Gram formula, associator transform, exceptional projection inversion, recovery of the oriented bivector and axis, and the exact Hilbert–Schmidt distance identity of Theorem 11.1. The generated coefficient table was additionally checked on all pairs of coordinate basis vectors (34816 exact integer Gram-entry comparisons); this is not a Lean certificate. The module is pending CI. Sharp norm constants and the refined topology are separate obligations.
