import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Fixed-degree polynomial bounds by an actual integral

For a fixed finite-dimensional space of continuous functions on a compact
space with a finite measure of full support, the supremum norm is bounded
by a constant times the actual integral of the absolute value. Applying
this to the image of the actual bounded-degree multivariate-polynomial
space gives a constant independent of all polynomial coefficients.

The constant here may depend on the fixed degree. No polynomial growth
in that degree is claimed. This is the norm-equivalence ingredient for
the fixed-high-order route to the main exponential conclusion of 20.3.
-/

namespace SedenionicHopf.PolynomialMeanBound

open MeasureTheory

noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- On every fixed finite-dimensional subspace of continuous functions,
the actual `L¹` integral controls all point evaluations uniformly. -/
theorem exists_integral_bound (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ p : C(K, ℝ), p ∈ V → ∀ x : K,
      ‖p x‖ ≤ C * ∫ y, ‖p y‖ ∂μ := by
  let L : V →ₗ[ℝ] Lp ℝ 1 μ :=
    (ContinuousMap.toLp 1 μ ℝ).toLinearMap.comp V.subtype
  have hL : Function.Injective L := by
    intro p q hpq
    apply Subtype.ext
    exact ContinuousMap.toLp_injective μ hpq
  obtain ⟨C, hC, hbound⟩ := L.injective_iff_antilipschitz.mp hL
  refine ⟨C, hC, ?_⟩
  intro p hp x
  let q : V := ⟨p, hp⟩
  have hnorm : ‖L q‖ = ∫ y, ‖p y‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := (1 : ENNReal)) μ p] with y hy
    exact congrArg norm hy
  calc
    ‖p x‖ ≤ ‖p‖ := p.norm_coe_le_norm x
    _ = ‖q‖ := rfl
    _ ≤ (C : ℝ) * ‖L q‖ := hbound.le_mul_norm (map_zero L) q
    _ = (C : ℝ) * ∫ y, ‖p y‖ ∂μ := by rw [hnorm]

/-- Restriction of an actual multivariate polynomial to continuous
coordinate functions on the compact integration domain. -/
def evaluationMap {m : ℕ} (coordinates : C(K, Fin m → ℝ)) :
    MvPolynomial (Fin m) ℝ →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => MvPolynomial.eval (coordinates x) p,
    p.continuous_eval.comp coordinates.continuous⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Actual polynomials of total degree at most `k`, evaluated on a fixed
compact measured coordinate domain, satisfy an `L¹`-to-supremum bound.
The chosen constant precedes the polynomial and its coefficients. -/
theorem exists_polynomial_integral_bound {m : ℕ}
    (coordinates : C(K, Fin m → ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k → ∀ x : K,
      ‖MvPolynomial.eval (coordinates x) p‖ ≤
        C * ∫ y, ‖MvPolynomial.eval (coordinates y) p‖ ∂μ := by
  let P := MvPolynomial.restrictTotalDegree (Fin m) ℝ k
  let L : P →ₗ[ℝ] C(K, ℝ) := (evaluationMap coordinates).comp P.subtype
  obtain ⟨C, hC, hbound⟩ := exists_integral_bound μ (LinearMap.range L)
  refine ⟨C, hC, ?_⟩
  intro p hp x
  apply hbound (evaluationMap coordinates p)
  exact ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin m) k p).mpr hp⟩, rfl⟩

end

end SedenionicHopf.PolynomialMeanBound
