import SedenionicHopf.PatchCover
import SedenionicHopf.PatchSchur
import SedenionicHopf.GaussianWindowNorms

/-!
# Uniform Bessel bounds from local Gaussian decay

Each patch has diameter within the range of Gaussian decay. Its Gram
kernel has absolute row integrals bounded by the full Gaussian mass,
so the Schur estimate on patches passes to a fixed multiple of the scale.
-/

namespace SedenionicHopf.PatchRows

open MeasureTheory Metric EuclideanWirtinger
open scoped Real InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- On a patch where the Gaussian bound holds, a row costs at most
the mass of the Gaussian on the whole space. -/
theorem row {n d : ℕ} (u : Source n → Source d) (hu : Continuous u)
    {K : ℝ} (hK : 0 ≤ K) (z : Source n) (r : ℝ) (x : Source n)
    (h : ∀ y ∈ ball z r, ‖⟪u x, u y⟫_ℂ‖ ≤ K * Real.exp (-π * ‖x - y‖ ^ 2 / 2)) :
    (∫ y in ball z r, ‖⟪u x, u y⟫_ℂ‖) ≤ K * 2 ^ n := by
  let f := fun y : Source n => Real.exp (-π * ‖y‖ ^ 2 / 2)
  obtain ⟨hi, hm⟩ := GaussianWindowNorms.gaussian (n := n) (by norm_num : (0 : ℝ) < 2)
  have hg : Integrable (fun y => K * f (x - y)) := (hi.comp_sub_left x).const_mul K
  have hc : Continuous (fun y => ‖⟪u x, u y⟫_ℂ‖) := (continuous_const.inner hu).norm
  have hb : IntegrableOn (fun y => ‖⟪u x, u y⟫_ℂ‖) (ball z r) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  calc
    _ ≤ ∫ y in ball z r, K * f (x - y) := setIntegral_mono_on hb hg.integrableOn
      measurableSet_ball h
    _ ≤ ∫ y, K * f (x - y) := setIntegral_le_integral hg
      (Filter.Eventually.of_forall fun _ => mul_nonneg hK (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self f volume x]
      exact congrArg (fun t : ℝ => K * t) hm

/-- Local Gaussian decay of the Gram kernel gives a Bessel constant
independent of both scales, the center and the target dimension. -/
theorem bessel (n : ℕ) (C₀ : ℝ) {H a K : ℝ} (hH : 0 < H) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Q R : ℝ}, 0 < Q → 0 < R → R ^ 2 ≤ H * Q →
      ∀ {d : ℕ} (u : Source n → Source d), Continuous u →
      (∀ x y, ‖x - y‖ ≤ a * Real.sqrt Q →
        ‖⟪u x, u y⟫_ℂ‖ ≤ K * Real.exp (-π * ‖x - y‖ ^ 2 / 2)) →
      ∀ (z : Source n) (v : Source d),
        (∫ x in ball z (C₀ * R), ‖⟪u x, v⟫_ℂ‖ ^ 2) ≤ A * ‖v‖ ^ 2 := by
  let δ := a / (2 * Real.sqrt H)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN, hc⟩ := PatchCover.cover n C₀ hδ
  refine ⟨N * (K * 2 ^ n), by positivity, ?_⟩
  intro Q R _ hR hscale d u hu h z v
  have hr : R ≤ Real.sqrt H * Real.sqrt Q := by
    rw [← Real.sqrt_mul hH.le]
    exact Real.le_sqrt_of_sq_le hscale
  have hd : δ * R + δ * R ≤ a * Real.sqrt Q := by
    calc
      _ = (2 * δ) * R := by ring
      _ ≤ (2 * δ) * (Real.sqrt H * Real.sqrt Q) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by
        rw [← mul_assoc, mul_comm 2 δ, mul_assoc δ,
          show δ * (2 * Real.sqrt H) = a from div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc N]
  refine hc (A := K * 2 ^ n * ‖v‖ ^ 2) hR (by positivity) (fun x => ‖⟪u x, v⟫_ℂ‖ ^ 2)
    ((hu.inner continuous_const).norm.pow 2) (fun _ => sq_nonneg _) ?_ z
  intro w
  refine PatchSchur.bound u hu w (A := K * 2 ^ n) (by positivity) ?_ v
  intro x hx
  refine row u hu hK w _ x ?_
  intro y hy
  apply h x y
  rw [← dist_eq_norm]
  exact (dist_triangle_right x y w).trans
    ((add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le).trans hd)

end

end SedenionicHopf.PatchRows
