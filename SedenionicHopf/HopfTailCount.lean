import Mathlib.Data.Real.Pi.Bounds
import SedenionicHopf.HopfPacking

/-!
# Pointwise multiplicity of the outward half-spaces in Theorem 20.19
-/

namespace SedenionicHopf.HopfTailCount

open EuclideanWirtinger Finset HopfPacking
open scoped Real RealInnerProductSpace

noncomputable section

variable {n : ℕ}
local notation "E" => Source n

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
at most like the (2n−1)-st power of the shifted square root. -/
theorem count (hn : 2 ≤ n) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r : ℝ} {s : Finset ι} {θ : ι → E},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ ξ : E, ((s.filter fun i => r-(M+2)/R ≤ ⟪ξ,θ i⟫).card : ℝ) ≤
        K * (1 + Real.sqrt (‖ξ‖^2-r^2+4*(M+2)))^(2*n-1) := by
  obtain ⟨K,hK,hb⟩ := local_count hn
  refine ⟨K,hK,?_⟩
  intro ι R r s θ hR hr hr' hθ hsep ξ
  refine hb (θ := θ) hR hr (Real.sqrt_nonneg _) ξ
    (fun i hi => hθ _ (mem_filter.mp hi).1)
    (fun i hi j hj => hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1) ?_
  intro i hi
  obtain ⟨hi',h⟩ := mem_filter.mp hi
  exact Real.le_sqrt_of_sq_le (displacement hM hR hr hr' (hθ i hi') h)

private theorem absorb (k : ℕ) (hM : 0 ≤ M) (hl : 1 ≤ l) (hl' : l ≤ 2)
    {u : ℝ} (hu : 0 ≤ u+4*(M+2)) :
    (1 + Real.sqrt (u+4*(M+2)))^k * Real.exp (π*(-u)/l) ≤
      k.factorial * Real.exp (2+π*(4*(M+2))) := by
  have hl₀ := zero_lt_one.trans_le hl
  have ht : u+4*(M+2) ≤ π*(u+4*(M+2))/l := by
    rw [le_div_iff₀ hl₀,mul_comm _ l]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hu
  let t := 2+π*(u+4*(M+2))/l
  have hs : 1 + Real.sqrt (u+4*(M+2)) ≤ t := by
    unfold t
    nlinarith only [ht,hu,Real.sq_sqrt hu,sq_nonneg (Real.sqrt (u+4*(M+2))-1)]
  have ht₀ : 0 ≤ t := le_trans (by positivity) hs
  have hb := (div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp t ht₀ k)
  rw [mul_comm] at hb
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hs k).trans hb)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold t
  rw [add_assoc,← add_div,← mul_add,add_right_comm u,add_neg_cancel,zero_add]
  exact add_le_add le_rfl (div_le_self (by positivity) hl)

/-- The radial exponential absorbs the complete directional multiplicity.
There is no upper restriction on the frequency in this pointwise estimate. -/
theorem multiplicity (hn : 2 ≤ n) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r l : ℝ} {s : Finset ι} {θ : ι → E},
      1 ≤ R → R/2 ≤ r → r ≤ 2*R → 1 ≤ l → l ≤ 2 →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
      ∀ ξ : E, (∑ i ∈ s, {x | r-(M+2)/R ≤ ⟪x,θ i⟫}.indicator
        (fun _ => Real.exp (π*(r^2-‖ξ‖^2)/l)) ξ) ≤ C := by
  obtain ⟨K,hK,h⟩ := count hn hM
  refine ⟨K * ((2*n-1).factorial * Real.exp (2+π*(4*(M+2)))),by positivity,?_⟩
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
  have ha := absorb (2*n-1) hM hl hl' hu
  rw [neg_sub] at ha
  refine (mul_le_mul_of_nonneg_right (h hR hr hr' hθ hsep ξ) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha hK.le

end
end SedenionicHopf.HopfTailCount
