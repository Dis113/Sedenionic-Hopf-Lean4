import SedenionicHopf.Packet
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds for the rescaled Gaussian tilt in Lemma 20.16

The parameters store the inverse width, the displacement from the
frequency center, and the two rescaled frame vectors. They range over a
fixed compact set even when the radius of the frequency circle grows.
-/

namespace SedenionicHopf.PacketKernelTilt

open MeasureTheory Metric EuclideanWirtinger Packet
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

abbrev Params := ℝ × Source 1 × Source 1 × Source 1

private def profile (w : Params × ℂ) : ℂ :=
  Real.exp (π * ‖w.1.2.1 + w.2.re • w.1.2.2.1 + w.2.im • w.1.2.2.2‖ ^ 2 * w.1.1 / 2)

private theorem smooth_profile : ContDiff ℝ ∞ profile := by
  have hv : ContDiff ℝ ∞ (fun w : Params × ℂ =>
      w.1.2.1 + w.2.re • w.1.2.2.1 + w.2.im • w.1.2.2.2) := by
    exact (contDiff_fst.snd.fst.add ((Complex.reCLM.contDiff.comp contDiff_snd).smul
      contDiff_fst.snd.snd.fst)).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul
      contDiff_fst.snd.snd.snd)
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (((contDiff_const.mul (hv.norm_sq ℝ)).mul contDiff_fst.fst).div_const _))

def factor (p : Params) (z : ℂ) := profile (p,z)

theorem smooth (p : Params) : ContDiff ℝ ∞ (factor p) :=
  smooth_profile.comp (contDiff_const.prodMk contDiff_id)

private theorem order (M : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Params, ‖p‖ ≤ 2 → ∀ z : ℂ, ‖z‖ ≤ M →
      ‖iteratedFDeriv ℝ k (factor p) z‖ ≤ B := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Params) 2).prod
    (isCompact_closedBall (0 : ℂ) M)).exists_bound_of_continuousOn
      (smooth_profile.continuous_iteratedFDeriv hk).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p hp z hz => ?_⟩
  let e := ContinuousLinearMap.inr ℝ Params ℂ
  have he : ‖e‖ ≤ 1 := by
    refine e.opNorm_le_bound zero_le_one (fun z => ?_)
    change ‖((0 : Params), z)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have hd : ContDiff ℝ ∞ (fun w => profile ((p,0) + w)) :=
    smooth_profile.comp (contDiff_const.add contDiff_id)
  have ha (z : ℂ) : (p,(0 : ℂ)) + e z = (p,z) := by
    change (p + 0, 0 + z) = _
    rw [add_zero, zero_add]
  have hf : factor p = (fun w => profile ((p,0) + w)) ∘ e := by
    funext z
    rw [Function.comp_apply, ha]
    rfl
  rw [hf, e.iteratedFDeriv_comp_right hd z hk, iteratedFDeriv_comp_add_left, ha]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans ?_
  exact (hB (p,z) ⟨by simpa using hp, by simpa using hz⟩).trans (le_max_right _ _)

/-- Uniform bound for the product, on the fixed support of the rescaled symbol. -/
theorem derivatives (M : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Params, ‖p‖ ≤ 2 → ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f →
      (∀ k : ℕ, k ≤ 12 → ∀ z : ℂ, ‖iteratedFDeriv ℝ k f z‖ ≤ A) →
      ∀ k ∈ ({0,12} : Finset ℕ), ∀ z : ℂ, ‖z‖ ≤ M →
        ‖iteratedFDeriv ℝ k (fun z => f z * factor p z) z‖ ≤ D := by
  choose B hB hb using order M
  let C (k : ℕ) := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A * B (k-i)
  have hc (k : ℕ) : 0 ≤ C k := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) hA) (hB _)
  refine ⟨max (C 0) (C 12), (hc 0).trans (le_max_left _ _), ?_⟩
  intro p hp f hf ha k hk z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hk' : k ≤ 12 := by omega
  refine (norm_iteratedFDeriv_mul_le hf (smooth p) z
    (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ∞)).trans ?_
  refine le_trans (b := C k) ?_ (by rcases hk with rfl|rfl; exact le_max_left _ _; exact le_max_right _ _)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (hi'.trans hk') z) (by positivity))
    (hb _ p hp z hz) (by positivity) (by positivity)

/-- Near the translated center all coefficients stay in one compact ball. -/
theorem normalize {R r l : ℝ} (hR : 1 ≤ R) {θ : Source 1} (hθ : ‖θ‖ = 1)
    (hl : 1 ≤ l) (hu : l ≤ 2) {h : Source 1} (hh : h ∈ ball (center r l θ) 1) :
    ∃ p : Params, ‖p‖ ≤ 2 ∧ ∀ m : Source 1 → ℂ,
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
  refine ⟨(l⁻¹, r • θ - l • J h, R⁻¹ • θ, J θ), ?_, ?_⟩
  · simp only [Prod.norm_def, max_le_iff, norm_smul, Real.norm_of_nonneg
      (show 0 ≤ R⁻¹ by positivity), Real.norm_of_nonneg (show 0 ≤ l⁻¹ by positivity),
      J, ComplexStructure.norm_J, hθ, mul_one]
    exact ⟨(inv_le_one_of_one_le₀ hl).trans (by norm_num),hd,
      (inv_le_one_of_one_le₀ hR).trans (by norm_num),by norm_num⟩
  · intro m
    funext z
    have he : point R r θ z - l • J h =
        r • θ - l • J h + z.re • (R⁻¹ • θ) + z.im • J θ := by
      rw [point, add_smul, smul_smul, div_eq_mul_inv]
      abel
    simp only [Function.comp_apply, tilted, factor, profile, he]
    congr 3
    ring

end
end SedenionicHopf.PacketKernelTilt
