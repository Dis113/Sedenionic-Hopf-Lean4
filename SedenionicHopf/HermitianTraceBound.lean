import SedenionicHopf.FubiniStudyHessian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A concrete trace bound for a positive Hermitian form

The proof uses elementary polarization and the genuine Euclidean norm.
It introduces no matrix norm or eigenvalue assumptions.
-/

namespace SedenionicHopf.HermitianTraceBound

open Complex Metric Set
open scoped ComplexConjugate BigOperators

noncomputable section

private theorem norm_entry_le_diagonal_sum {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V → V →L[ℂ] ℂ)
    (hs : ∀ u w, B u w = conj (B w u))
    (hp : ∀ u, 0 ≤ (B u u).re) (u w : V) :
    ‖B u w‖ ≤ (B u u).re + (B w w).re := by
  have hadd (a b c : V) : B (a + b) c = B a c + B b c := by
    rw [hs, map_add, map_add, ← hs, ← hs]
  have hsub (a b c : V) : B (a - b) c = B a c - B b c := by
    rw [hs, map_sub, map_sub, ← hs, ← hs]
  have hsmul (a : ℂ) (b c : V) : B (a • b) c = conj a * B b c := by
    rw [hs, map_smul, smul_eq_mul, map_mul, ← hs]
  have hr : (B w u).re = (B u w).re := by simpa using congrArg Complex.re (hs w u)
  have hi : (B w u).im = -(B u w).im := by simpa using congrArg Complex.im (hs w u)
  have hplus := hp (u + w)
  have hminus := hp (u - w)
  have hip := hp (u + I • w)
  have him := hp (u - I • w)
  simp only [hadd, hsub, hsmul, map_add, map_sub, map_smul,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, hr, hi] at hplus hminus hip him
  have hre : |(B u w).re| ≤ ((B u u).re + (B w w).re) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have him' : |(B u w).im| ≤ ((B u u).re + (B w w).re) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    ‖B u w‖ ≤ |(B u w).re| + |(B u w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (B u u).re + (B w w).re := by linarith

/-- A positive Hermitian form is bounded in a coordinate direction by
its actual diagonal trace and the Euclidean norm of the second vector. -/
theorem norm_coordinate_apply_le {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)
    (hs : ∀ u w, B u w = conj (B w u))
    (hp : ∀ u, 0 ≤ (B u u).re)
    (j : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    ‖B (EuclideanSpace.single j (1 : ℂ)) w‖ ≤
      2 * n * (∑ k : Fin n,
        (B (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ))).re) * ‖w‖ := by
  classical
  let e : Fin n → EuclideanSpace ℂ (Fin n) := fun k => EuclideanSpace.single k 1
  let T : ℝ := ∑ k : Fin n, (B (e k) (e k)).re
  have hT : 0 ≤ T := Finset.sum_nonneg (fun k _ => hp (e k))
  have hdiag (k : Fin n) : (B (e k) (e k)).re ≤ T :=
    Finset.single_le_sum (fun i _ => hp (e i)) (Finset.mem_univ k)
  have hentry (k : Fin n) : ‖B (e j) (e k)‖ ≤ 2 * T := by
    exact (norm_entry_le_diagonal_sum B hs hp (e j) (e k)).trans (by linarith [hdiag j, hdiag k])
  have hw : w = ∑ k : Fin n, w k • e k := by
    ext k
    change w k = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) k)
      (∑ l : Fin n, w l • e l)
    rw [map_sum]
    simp [e, PiLp.projₗ, EuclideanSpace.single_apply]
  calc
    ‖B (e j) w‖ = ‖∑ k : Fin n, w k * B (e j) (e k)‖ := by
      conv_lhs => rw [hw, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ k : Fin n, ‖w k‖ * ‖B (e j) (e k)‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ) (fun k => w k * B (e j) (e k))
    _ ≤ ∑ _k : Fin n, ‖w‖ * (2 * T) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul (PiLp.norm_apply_le w k) (hentry k) (norm_nonneg _) (norm_nonneg _)
    _ = 2 * n * T * ‖w‖ := by simp; ring

section MetricDeficit

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The literal sum of the directional Fubini--Study metric deficits in
the standard orthonormal complex coordinate directions. -/
def traceDeficit (F : EuclideanSpace ℂ (Fin n) → E) (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ j : Fin n,
    (1 - DirectionalFubiniStudy.directionalMetric F x (EuclideanSpace.single j (1 : ℂ)))

/-- The normalized directional trace of the actual Fubini--Study metric. -/
def energyDensity (F : EuclideanSpace ℂ (Fin n) → E) (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (∑ j : Fin n,
    DirectionalFubiniStudy.directionalMetric F x (EuclideanSpace.single j (1 : ℂ))) / n

/-- The trace deficit is `n` times the normalized energy deficit. -/
theorem traceDeficit_eq_mul_energyDeficit [NeZero n]
    (F : EuclideanSpace ℂ (Fin n) → E) (x : EuclideanSpace ℂ (Fin n)) :
    traceDeficit F x = n * (1 - energyDensity F x) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold traceDeficit energyDensity
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn]

variable [CompleteSpace E]

/-- Contractivity and a small actual trace deficit control the actual
mixed Hessian in each unit coordinate direction. The norm on the other
direction is the Euclidean norm, and the bound is independent of the
target dimension. -/
theorem norm_mixedHessian_coordinate_le_of_trace_deficit
    {F : EuclideanSpace ℂ (Fin n) → E} {U : Set (EuclideanSpace ℂ (Fin n))}
    {x : EuclideanSpace ℂ (Fin n)} (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0) (hx : x ∈ U)
    (hcontract : ∀ u : EuclideanSpace ℂ (Fin n),
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2)
    {ε : ℝ} (hdeficit : traceDeficit F x ≤ n * ε)
    (j : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    ‖MixedComplexHessian.mixedHessian (ControlledHolomorphicGauge.potentialError F) x
      (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ 2 * Real.pi * (n : ℝ) ^ 2 * ε * ‖w‖ := by
  classical
  let v := ControlledHolomorphicGauge.potentialError F
  have hv : ContDiffAt ℝ 2 v x :=
    (FubiniStudyHessian.contDiffOn_potentialError hF h0).contDiffAt (hU.mem_nhds hx)
  let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := fun u =>
    -CauchyProjectionError.barDerivative
      (fun ζ : ℂ => WirtingerCovector.covector v (x + ζ • u)) 0
  have hB (u w : EuclideanSpace ℂ (Fin n)) :
      B u w = -MixedComplexHessian.mixedHessian v x u w := by
    simp only [B, ContinuousLinearMap.neg_apply]
    congr 1
    simpa only [zero_smul, add_zero] using
      MixedComplexHessian.barDerivative_affine_line_covector_apply
        (x := x) (u := u) (z := 0) (by simpa only [zero_smul, add_zero] using hv) w
  have hs : ∀ u w, B u w = conj (B w u) := by
    intro u w
    rw [hB, hB, map_neg, ← MixedComplexHessian.mixedHessian_conj_symm hv u w]
  have hp : ∀ u, 0 ≤ (B u u).re := by
    intro u
    rw [hB, FubiniStudyHessian.mixedHessian_potentialError_self hU hF h0 hx]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
      (sub_nonpos.mpr (hcontract u)))
  have htrace : (∑ k : Fin n,
      (B (EuclideanSpace.single k (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ))).re) =
      Real.pi * traceDeficit F x := by
    unfold traceDeficit
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hB, FubiniStudyHessian.mixedHessian_potentialError_self hU hF h0 hx]
    simp only [Complex.neg_re, Complex.ofReal_re, EuclideanSpace.norm_single,
      norm_one, one_pow]
    ring
  calc
    ‖MixedComplexHessian.mixedHessian v x (EuclideanSpace.single j (1 : ℂ)) w‖ =
        ‖B (EuclideanSpace.single j (1 : ℂ)) w‖ := by rw [hB, norm_neg]
    _ ≤ 2 * n * (Real.pi * traceDeficit F x) * ‖w‖ := by
      simpa only [htrace] using norm_coordinate_apply_le B hs hp j w
    _ = (2 * Real.pi * n * ‖w‖) * traceDeficit F x := by ring
    _ ≤ (2 * Real.pi * n * ‖w‖) * (n * ε) :=
      mul_le_mul_of_nonneg_left hdeficit (by positivity)
    _ = 2 * Real.pi * (n : ℝ) ^ 2 * ε * ‖w‖ := by ring

/-- The normalized pointwise energy deficit gives the same concrete
coordinate mixed-Hessian estimate. -/
theorem norm_mixedHessian_coordinate_le_of_energy_deficit [NeZero n]
    {F : EuclideanSpace ℂ (Fin n) → E} {U : Set (EuclideanSpace ℂ (Fin n))}
    {x : EuclideanSpace ℂ (Fin n)} (hU : IsOpen U) (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0) (hx : x ∈ U)
    (hcontract : ∀ u : EuclideanSpace ℂ (Fin n),
      DirectionalFubiniStudy.directionalMetric F x u ≤ ‖u‖ ^ 2)
    {ε : ℝ} (hdeficit : 1 - energyDensity F x ≤ ε)
    (j : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    ‖MixedComplexHessian.mixedHessian (ControlledHolomorphicGauge.potentialError F) x
      (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ 2 * Real.pi * (n : ℝ) ^ 2 * ε * ‖w‖ := by
  apply norm_mixedHessian_coordinate_le_of_trace_deficit hU hF h0 hx hcontract
  rw [traceDeficit_eq_mul_energyDeficit]
  exact mul_le_mul_of_nonneg_left hdeficit (Nat.cast_nonneg n)

end MetricDeficit

end
end SedenionicHopf.HermitianTraceBound
