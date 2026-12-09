import SedenionicHopf.DensityFaces
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The compatible states form an exposed convex face

This supplies the geometric face assertion in Theorem 6.2 of v4.13.
The unknown state is an arbitrary complex positive-semidefinite matrix
of trace one.  The exposing functional is minus its witness expectation.
-/

namespace SedenionicHopf.DensityExposed

open Matrix MatrixWitness QuantumSupport FiniteMeasurements WitnessKernels DensityUniqueness
open scoped Matrix BigOperators ComplexOrder

noncomputable section

/-- All complex density matrices in the fixed ambient sixteen-dimensional space. -/
def allDensity : Set CMat :=
  {R | R.PosSemidef ∧ Matrix.trace R = 1}

/-- The 27 literal coordinate observations of the manuscript's real unit target. -/
def compatibleStates (s : State) : Set CMat :=
  {R | R.PosSemidef ∧ Matrix.trace R = 1 ∧
    ∀ j : Fin 3, ∀ i : Fin 9,
      expect R (obs j (basisDir i)) = toDir (target j s) i}

/-- The trace pairing of two Hermitian matrices is real, so taking its real
part in `expect` retains the full complex trace used in the manuscript. -/
theorem trace_mul_eq_ofReal_expect {ι : Type*} [Fintype ι]
    (R C : Matrix ι ι ℂ) (hR : R.IsHermitian) (hC : C.IsHermitian) :
    Matrix.trace (R * C) = (expect R C : ℂ) := by
  have hstar : star (Matrix.trace (R * C)) = Matrix.trace (R * C) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hC.eq, hR.eq,
      Matrix.trace_mul_comm]
  have hconj : starRingEnd ℂ (Matrix.trace (R * C)) = Matrix.trace (R * C) := by
    simpa only [Complex.star_def] using hstar
  exact (Complex.conj_eq_iff_re.mp hconj).symm

theorem obs_hermitian (j : Fin 3) (n : Block) : (obs j n).IsHermitian := by
  apply complexify_hermitian
  fin_cases j
  · exact gamma_symm n
  · exact conjugate_symm rho n
  · exact conjugate_symm (-rho) n

/-- The real-coordinate predicate is exactly the literal complex-trace
measurement predicate for positive-semidefinite complex states. -/
theorem compatibleStates_iff_complex_trace (s : State) (R : CMat) :
    R ∈ compatibleStates s ↔
      R.PosSemidef ∧ Matrix.trace R = 1 ∧
        ∀ j : Fin 3, ∀ i : Fin 9,
          Matrix.trace (R * obs j (basisDir i)) = (toDir (target j s) i : ℂ) := by
  constructor
  · rintro ⟨hR, ht, hm⟩
    refine ⟨hR, ht, fun j i => ?_⟩
    rw [trace_mul_eq_ofReal_expect R _ hR.isHermitian (obs_hermitian j _), hm j i]
  · rintro ⟨hR, ht, hm⟩
    refine ⟨hR, ht, fun j i => ?_⟩
    simpa only [expect, Complex.ofReal_re] using congrArg Complex.re (hm j i)

theorem compatibleStates_eq_witness (s : State) (hs : IsUnitSource s) :
    compatibleStates s =
      {R | R.PosSemidef ∧ Matrix.trace R = 1 ∧ complexify (W3 s) * R = 0} := by
  ext R
  constructor
  · rintro ⟨hR, ht, hm⟩
    refine ⟨hR, ht, ?_⟩
    have h := (finite_exact_support Finset.univ s hs R hR ht).mp
      (by simpa using hm)
    simpa only [selectedWitness_all] using h
  · rintro ⟨hR, ht, hw⟩
    refine ⟨hR, ht, ?_⟩
    have h := (finite_exact_support Finset.univ s hs R hR ht).mpr
      (by simpa only [selectedWitness_all] using hw)
    simpa using h

theorem sourceDensity_mem (s : State) (hs : IsUnitSource s) :
    sourceDensity s ∈ compatibleStates s := by
  rw [compatibleStates_eq_witness s hs]
  exact ⟨sourceDensity_psd s, sourceDensity_trace s hs,
    sourceDensity_supported (W3 s) s (sourceVector_in_kernel s hs)⟩

theorem compatibleStates_nonempty (s : State) (hs : IsUnitSource s) :
    (compatibleStates s).Nonempty :=
  ⟨sourceDensity s, sourceDensity_mem s hs⟩

private theorem witness_psd (s : State) (hs : IsUnitSource s) :
    (complexify (W3 s)).PosSemidef := by
  simpa only [selectedWitness_all] using selectedWitness_psd Finset.univ s hs

theorem compatibleStates_eq_zero (s : State) (hs : IsUnitSource s) :
    compatibleStates s =
      {R ∈ allDensity | expect R (complexify (W3 s)) = 0} := by
  rw [compatibleStates_eq_witness s hs]
  ext R
  constructor
  · rintro ⟨hR, ht, hw⟩
    exact ⟨⟨hR, ht⟩, (expect_zero_iff R _ hR (witness_psd s hs)).mpr hw⟩
  · rintro ⟨⟨hR, ht⟩, hz⟩
    exact ⟨hR, ht, (expect_zero_iff R _ hR (witness_psd s hs)).mp hz⟩

/-- Continuous real functional whose maximum on density matrices is zero. -/
def witnessFunctional (s : State) : CMat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (-(expectationLin (complexify (W3 s))))

theorem witnessFunctional_apply (s : State) (R : CMat) :
    witnessFunctional s R = -expect R (complexify (W3 s)) := by
  change -expect (complexify (W3 s)) R = -expect R (complexify (W3 s))
  unfold expect
  rw [Matrix.trace_mul_comm]

theorem compatibleStates_isExposed (s : State) (hs : IsUnitSource s) :
    IsExposed ℝ allDensity (compatibleStates s) := by
  intro _
  refine ⟨witnessFunctional s, ?_⟩
  have hzero := compatibleStates_eq_zero s hs
  have hsrc := sourceDensity_mem s hs
  rw [hzero] at hsrc
  rw [hzero]
  ext R
  constructor
  · rintro ⟨hR, hz⟩
    refine ⟨hR, ?_⟩
    intro S hS
    rw [witnessFunctional_apply, witnessFunctional_apply, hz]
    simpa only [neg_zero] using
      neg_nonpos.mpr (expect_nonneg S _ hS.1 (witness_psd s hs))
  · rintro ⟨hR, hmax⟩
    refine ⟨hR, ?_⟩
    have hm := hmax (sourceDensity s) hsrc.1
    rw [witnessFunctional_apply, witnessFunctional_apply, hsrc.2] at hm
    have hn := expect_nonneg R _ hR.1 (witness_psd s hs)
    linarith

private theorem posSemidef_real_smul (R : CMat) (hR : R.PosSemidef)
    (a : ℝ) (ha : 0 ≤ a) : (a • R).PosSemidef := by
  rw [real_smul_matrix]
  constructor
  · change ((a : ℂ) • R)ᴴ = (a : ℂ) • R
    simpa only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      using congrArg (fun M : CMat => (a : ℂ) • M) hR.isHermitian
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr ha) (hR.2 x)

theorem allDensity_convex : Convex ℝ allDensity := by
  intro R hR S hS a b ha hb hab
  refine ⟨(posSemidef_real_smul R hR.1 a ha).add
    (posSemidef_real_smul S hS.1 b hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hR.2, hS.2]
  simpa only [Complex.real_smul, smul_eq_mul, mul_one, ← Complex.ofReal_add,
    Complex.ofReal_one] using congrArg Complex.ofReal hab

theorem compatibleStates_convex (s : State) (hs : IsUnitSource s) :
    Convex ℝ (compatibleStates s) :=
  (compatibleStates_isExposed s hs).convex allDensity_convex

theorem compatibleStates_isExtreme (s : State) (hs : IsUnitSource s) :
    IsExtreme ℝ allDensity (compatibleStates s) :=
  (compatibleStates_isExposed s hs).isExtreme

end

end SedenionicHopf.DensityExposed
