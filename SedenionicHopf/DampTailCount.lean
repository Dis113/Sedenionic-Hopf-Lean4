import Mathlib.Data.Real.Pi.Bounds
import SedenionicHopf.DampTailPacking

/-!
# Pointwise multiplicity of the outward half-planes in (outertail34)
-/

namespace SedenionicHopf.DampTailCount

open EuclideanWirtinger Finset Packet DampTailPacking
open scoped Real RealInnerProductSpace

noncomputable section

local notation "E" => Source 1

variable {M R r l : ℝ}

private theorem displacement (hM : 0 ≤ M) (hR : 1 ≤ R) (hr : R/2 ≤ r)
    (hr' : r ≤ 2*R) {θ ξ : E} (hθ : ‖θ‖ = 1)
    (hx : r-(M+2)/R ≤ ⟪ξ,θ⟫) :
    ‖ξ - r • θ‖^2 ≤ ‖ξ‖^2-r^2+4*(M+2) := by
  have hR' := zero_lt_one.trans_le hR
  have hr₀ : 0 ≤ r := by linarith
  have hd : r*((M+2)/R) ≤ 2*(M+2) := by
    refine (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (M+2)/R)).trans_eq ?_
    field_simp
    ring
  rw [norm_sub_sq_real,norm_smul_of_nonneg hr₀,hθ,mul_one,real_inner_smul_right]
  linarith only [hd,mul_le_mul_of_nonneg_left hx hr₀]

/-- In the thin radial variable the number of active directions grows
at most like the square root of the excess plus a fixed constant. -/
theorem count (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r : ℝ} {s : Finset ι} {θ : ι → E},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ ξ : E, ((s.filter fun i => r-(M+2)/R ≤ ⟪ξ,θ i⟫).card : ℝ) ≤
        K * (1 + Real.sqrt (‖ξ‖^2-r^2+4*(M+2))) := by
  obtain ⟨K,hK,hb⟩ := local_count
  refine ⟨K,hK,?_⟩
  intro ι R r s θ hR hr hr' hθ hsep ξ
  refine hb (θ := θ) hR hr (Real.sqrt_nonneg _) ξ
    (fun i hi => hθ _ (mem_filter.mp hi).1)
    (fun i hi j hj => hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1) ?_
  intro i hi
  obtain ⟨hi',h⟩ := mem_filter.mp hi
  exact Real.le_sqrt_of_sq_le (displacement hM hR hr hr' (hθ i hi') h)

private theorem absorb (hM : 0 ≤ M) (hl : 1 ≤ l) (hl' : l ≤ 2)
    {u : ℝ} (hu : 0 ≤ u+4*(M+2)) :
    (1 + Real.sqrt (u+4*(M+2))) * Real.exp (π*(-u)/l) ≤ 2 * Real.exp (π*(4*(M+2))) := by
  have hl₀ := zero_lt_one.trans_le hl
  have ht : u+4*(M+2) ≤ π*(u+4*(M+2))/l := by
    rw [le_div_iff₀ hl₀,mul_comm _ l]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hu
  have hd : 1 + Real.sqrt (u+4*(M+2)) ≤ 2 * Real.exp (π*(u+4*(M+2))/l) := by
    nlinarith only [ht,hu,Real.sq_sqrt hu,sq_nonneg (Real.sqrt (u+4*(M+2))-1),
      Real.add_one_le_exp (π*(u+4*(M+2))/l)]
  refine (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,← add_div,← mul_add,add_right_comm u,add_neg_cancel,zero_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_self (by positivity) hl)) (by norm_num)

/-- The radial exponential absorbs the complete directional multiplicity.
There is no upper restriction on the frequency in this pointwise estimate. -/
theorem multiplicity (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r l : ℝ} {s : Finset ι} {θ : ι → E},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R → 1 ≤ l → l ≤ 2 →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ ξ : E, (∑ i ∈ s, {x | r-(M+2)/R ≤ ⟪x,θ i⟫}.indicator
        (fun _ => Real.exp (π*(r^2-‖ξ‖^2)/l)) ξ) ≤ C := by
  obtain ⟨K,hK,h⟩ := count hM
  refine ⟨K * (2 * Real.exp (π*(4*(M+2)))),by positivity,?_⟩
  intro ι R r l s θ hR hr hr' hl hl' hθ hsep ξ
  let t := s.filter fun i => r-(M+2)/R ≤ ⟪ξ,θ i⟫
  let e := Real.exp (π*(r^2-‖ξ‖^2)/l)
  have he : (∑ i ∈ s, {x | r-(M+2)/R ≤ ⟪x,θ i⟫}.indicator (fun _ => e) ξ) =
      (t.card : ℝ) * e := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    simp only [Set.indicator,Set.mem_setOf_eq]
  rw [he]
  rcases t.eq_empty_or_nonempty with h₀|⟨i,hi⟩
  · rw [h₀,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨hi',hx⟩ := mem_filter.mp hi
  have hu := (sq_nonneg _).trans (displacement hM hR hr hr' (hθ i hi') hx)
  have ha := absorb hM hl hl' hu
  rw [neg_sub] at ha
  refine (mul_le_mul_of_nonneg_right (h hR hr hr' hθ hsep ξ) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha hK.le

end
end SedenionicHopf.DampTailCount
