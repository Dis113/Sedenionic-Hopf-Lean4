import SedenionicHopf.Tube
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds for the rescaled Gaussian tilt in Theorem 20.19

The parameters store the inverse width, the displacement from the
frequency center, the inverse scale and a unit normal. They range over
a fixed compact set even as the radius of the frequency sphere grows.
-/

namespace SedenionicHopf.TubeKernelTilt

open MeasureTheory Metric EuclideanWirtinger HopfCapChart Tube
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

variable {n : ℕ}

abbrev Params (n : ℕ) := ℝ × Source n × ℝ × Source n

private def gaussian (w : Params n × Source n) : ℂ :=
  Real.exp (π * ‖w.1.2.1 + (w.1.2.2.1 * ⟪w.2,w.1.2.2.2⟫) • w.1.2.2.2 +
    transverse w.1.2.2.2 w.2‖ ^ 2 * w.1.1 / 2)

private theorem smooth_gaussian : ContDiff ℝ ∞ (gaussian (n := n)) := by
  have hx : ContDiff ℝ ∞ (fun w : Params n × Source n => ⟪w.2,w.1.2.2.2⟫) :=
    contDiff_snd.inner ℝ contDiff_fst.snd.snd.snd
  have hv : ContDiff ℝ ∞ (fun w : Params n × Source n => w.1.2.1 +
      (w.1.2.2.1 * ⟪w.2,w.1.2.2.2⟫) • w.1.2.2.2 + transverse w.1.2.2.2 w.2) :=
    (contDiff_fst.snd.fst.add ((contDiff_fst.snd.snd.fst.mul hx).smul
      contDiff_fst.snd.snd.snd)).add (contDiff_snd.sub (hx.smul contDiff_fst.snd.snd.snd))
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (((contDiff_const.mul (hv.norm_sq ℝ)).mul contDiff_fst.fst).div_const _))

def factor (p : Params n) (z : Source n) := gaussian (p,z)

theorem smooth (p : Params n) : ContDiff ℝ ∞ (factor p) :=
  smooth_gaussian.comp (contDiff_const.prodMk contDiff_id)

private theorem fixed_order (M : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Params n, ‖p‖ ≤ 2 → ∀ z : Source n, ‖z‖ ≤ M →
      ‖iteratedFDeriv ℝ k (factor p) z‖ ≤ B := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Params n) 2).prod
    (isCompact_closedBall (0 : Source n) M)).exists_bound_of_continuousOn
      ((smooth_gaussian (n := n)).continuous_iteratedFDeriv hk).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p hp z hz => ?_⟩
  let e := ContinuousLinearMap.inr ℝ (Params n) (Source n)
  have he : ‖e‖ ≤ 1 := by
    refine e.opNorm_le_bound zero_le_one (fun z => ?_)
    change ‖((0 : Params n), z)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have hd : ContDiff ℝ ∞ (fun w => gaussian ((p,0) + w)) :=
    smooth_gaussian.comp (contDiff_const.add contDiff_id)
  have ha (z : Source n) : (p,(0 : Source n)) + e z = (p,z) := by
    change (p + 0, 0 + z) = _
    rw [add_zero, zero_add]
  have hf : factor p = (fun w => gaussian ((p,0) + w)) ∘ e := by
    funext z
    rw [Function.comp_apply, ha]
    rfl
  rw [hf, e.iteratedFDeriv_comp_right hd z hk, iteratedFDeriv_comp_add_left, ha]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans ?_
  exact (hB (p,z) ⟨by simpa using hp, by simpa using hz⟩).trans (le_max_right _ _)

/-- Uniform bound for the product, on the fixed support of the rescaled symbol. -/
theorem derivatives (N : ℕ) (M : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Params n, ‖p‖ ≤ 2 → ∀ f : Source n → ℂ, ContDiff ℝ ∞ f →
      (∀ k : ℕ, k ≤ N → ∀ z : Source n, ‖iteratedFDeriv ℝ k f z‖ ≤ A) →
      ∀ k ∈ ({0,N} : Finset ℕ), ∀ z : Source n, ‖z‖ ≤ M →
        ‖iteratedFDeriv ℝ k (fun z => f z * factor p z) z‖ ≤ D := by
  choose B hB hb using fixed_order (n := n) M
  let C (k : ℕ) := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A * B (k-i)
  have hc (k : ℕ) : 0 ≤ C k := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) hA) (hB _)
  refine ⟨max (C 0) (C N), (hc 0).trans (le_max_left _ _), ?_⟩
  intro p hp f hf ha k hk z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hk' : k ≤ N := by omega
  refine (norm_iteratedFDeriv_mul_le hf (smooth p) z
    (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ∞)).trans ?_
  refine le_trans (b := C k) ?_ (by rcases hk with rfl|rfl; exact le_max_left _ _; exact le_max_right _ _)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (hi'.trans hk') z) (by positivity))
    (hb _ p hp z hz) (by positivity) (by positivity)

/-- Near the translated center all coefficients stay in one compact ball. -/
theorem normalize {R r l : ℝ} (hR : 1 ≤ R) {θ : Source n} (hθ : ‖θ‖ = 1)
    (hl : 1 ≤ l) (hu : l ≤ 2) {h : Source n} (hh : h ∈ ball (center r l θ) 1) :
    ∃ p : Params n, ‖p‖ ≤ 2 ∧ ∀ m : Source n → ℂ,
      tilted l h m ∘ point R r θ = fun z => (m ∘ point R r θ) z * factor p z := by
  have hl' : 0 < l := by linarith
  have hr' : 0 < R := by linarith
  have hc : l • J (center r l θ) = r • θ := by
    rw [center, map_smul, J, ComplexStructure.J_sq, smul_neg, neg_smul, neg_neg,
      smul_smul, mul_div_cancel₀ _ hl'.ne']
  have hd : ‖r • θ - l • J h‖ ≤ 2 := by
    rw [← hc, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hl'.le, J,
      ComplexStructure.norm_J, ← dist_eq_norm, dist_comm]
    exact (mul_le_of_le_one_right hl'.le (mem_ball.mp hh).le).trans hu
  refine ⟨(l⁻¹, r • θ - l • J h, R⁻¹, θ), ?_, ?_⟩
  · simp only [Prod.norm_def, max_le_iff, Real.norm_of_nonneg
      (show 0 ≤ R⁻¹ by positivity), Real.norm_of_nonneg (show 0 ≤ l⁻¹ by positivity),
      hθ]
    exact ⟨(inv_le_one_of_one_le₀ hl).trans (by norm_num),hd,
      (inv_le_one_of_one_le₀ hR).trans (by norm_num),by norm_num⟩
  · intro m
    funext z
    have he : point R r θ z - l • J h =
        r • θ - l • J h + (R⁻¹ * ⟪z,θ⟫) • θ + transverse θ z := by
      rw [point, add_smul, div_eq_mul_inv, mul_comm R⁻¹]
      abel
    simp only [Function.comp_apply, tilted, factor, gaussian, he]
    congr 3
    ring

end
end SedenionicHopf.TubeKernelTilt
