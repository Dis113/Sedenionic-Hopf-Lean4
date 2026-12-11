import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Summing the normalized planar annuli

The weight (i² + 1) exp(-i) controls both parts of the restriction
estimate on arbitrary finite sets of indices. Choosing the exterior
offset once makes its total cost at most half the lower bound.
-/

namespace SedenionicHopf.RestrictSum

open Filter
open scoped Real Topology

noncomputable section

private def weight (i : ℕ) : ℝ := ((i : ℝ)^2 + 1) * Real.exp (-i)

private theorem summable_weight : Summable weight := by
  change Summable (fun i => weight i)
  simpa only [weight, add_mul, one_mul, neg_one_mul] using
    (Real.summable_pow_mul_exp_neg_nat_mul 2 zero_lt_one).add Real.summable_exp_neg_nat

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  positivity

private theorem majorant {A D R l N L : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hr : 0 < R) (hl : 1 ≤ l) (hn : 0 ≤ N) (hL : 0 ≤ L) (i : ℕ) :
    ((i : ℝ)+1) * (A * (1+(i:ℝ)+L)^((1:ℝ)/4) * Real.exp (π*l*(R^2-i)/2) /
      R^((3:ℝ)/2) * N + D * Real.exp (-π*l*(i+L))) ≤
    weight i * (2 * (1+L) * A * (Real.exp (π*l*R^2/2) / R^((3:ℝ)/2) * N) +
      2 * D * Real.exp (-L)) := by
  have hi : 0 ≤ (i:ℝ) := by positivity
  have ht : 2 ≤ π*l := Real.two_le_pi.trans (le_mul_of_one_le_right Real.pi_pos.le hl)
  have hmain : Real.exp (π*l*(R^2-i)/2) ≤ Real.exp (-i) * Real.exp (π*l*R^2/2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ht hi]
  have htail : Real.exp (-π*l*(i+L)) ≤ Real.exp (-i) * Real.exp (-L) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (le_trans one_le_two ht) (add_nonneg hi hL)]
  have hpoly : ((i:ℝ)+1) * (1+(i:ℝ)+L)^((1:ℝ)/4) ≤
      2 * (1+L) * ((i:ℝ)^2+1) := by
    have hw : (1+(i:ℝ)+L)^((1:ℝ)/4) ≤ (1+L) * ((i:ℝ)+1) := by
      calc
        _ ≤ 1+(i:ℝ)+L := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by linarith : 1 ≤ 1+(i:ℝ)+L) (by norm_num : (1:ℝ)/4 ≤ 1)
        _ ≤ _ := by linarith only [mul_nonneg hL hi]
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    linarith only [mul_nonneg (show 0 ≤ 1+L by positivity) (sq_nonneg ((i:ℝ)-1))]
  have hi' : (i:ℝ)+1 ≤ 2 * ((i:ℝ)^2 + 1) := by
    linarith only [sq_nonneg ((i:ℝ)-1), sq_nonneg (i:ℝ), hi]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hpoly hmain (by positivity) (by positivity))
    (by positivity : 0 ≤ A / R^((3:ℝ)/2) * N)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hi' htail (by positivity) (by positivity)) hD
  unfold weight
  convert add_le_add h₁ h₂ using 1 <;> ring

/-- A single offset and a single positive lower constant work for every
finite family of shell contributions, scale and admissible Gaussian parameter. -/
theorem lower {b A D : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ L c : ℝ, 20 ≤ L ∧ 0 < c ∧ ∀ (s : Finset ℕ) (u : ℕ → ℝ) {R l N : ℝ},
      0 < R → 1 ≤ l → 0 ≤ N → b ≤ ∑ i ∈ s, ((i : ℝ)+1) * u i →
      (∀ i ∈ s, u i ≤ A * (1+(i:ℝ)+L)^((1:ℝ)/4) * Real.exp (π*l*(R^2-i)/2) /
        R^((3:ℝ)/2) * N + D * Real.exp (-π*l*(i+L))) →
      c * R^((3:ℝ)/2) * Real.exp (-(π*l*R^2/2)) ≤ N := by
  let W := ∑' i, weight i
  have hw : 0 ≤ W := tsum_nonneg weight_nonneg
  have ht : Tendsto (fun L : ℝ => W * (2 * D * Real.exp (-L))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * D)).const_mul W
  obtain ⟨L, hL, herr⟩ := ((eventually_ge_atTop (20:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hb)))).exists
  have hL₀ : 0 ≤ L := by linarith
  let K := W * (2 * (1+L) * A) + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨L, b/2/K, hL, by positivity, ?_⟩
  intro s u R l N hr hl hn hu h
  let X := Real.exp (π*l*R^2/2) / R^((3:ℝ)/2) * N
  have hx : 0 ≤ X := by unfold X; positivity
  have hs : b ≤ W * (2 * (1+L) * A * X + 2 * D * Real.exp (-L)) := by
    refine hu.trans ((Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (h i hi) (by positivity : 0 ≤ (i:ℝ)+1)).trans
        (majorant hA hD hr hl hn hL₀ i)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (summable_weight.sum_le_tsum s fun i _ => weight_nonneg i) (by positivity)
  have hc : b/2/K ≤ X := by
    rw [div_le_iff₀ hk]
    unfold K
    change W * (2 * D * Real.exp (-L)) < b/2 at herr
    linarith only [hs, herr, hx]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (Real.exp_nonneg _)).trans_eq ?_
  unfold X
  rw [Real.exp_neg]
  field_simp

end
end SedenionicHopf.RestrictSum
