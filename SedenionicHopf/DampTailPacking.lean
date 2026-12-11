import SedenionicHopf.OuterTreeCombine

/-!
# Counting separated directions inside a moving disk
-/

namespace SedenionicHopf.DampTailPacking

open EuclideanWirtinger Finset Packet OuterTree
open scoped Real RealInnerProductSpace

noncomputable section

local notation "E" => Source 1

open private OuterTree.coord from SedenionicHopf.OuterTreeSector
open private OuterTree.ordered from SedenionicHopf.OuterTreeEnumeration

variable {R r t : ℝ} {ι : Type} {s : Finset ι} {θ : ι → E}

private theorem slope_upper {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : ‖u - v‖ ≤ 1) : |slope v u| ≤ 2 * ‖u - v‖ := by
  have h := (OuterTree.coord hv hu hd).1
  have h' : 0 < ⟪u, v⟫ := by linarith
  have hy := abs_real_inner_le_norm (u-v) (J v)
  rw [inner_sub_left, (ComplexStructure.canonical 1).inner_self_J, sub_zero,
    J.norm_map, hv, mul_one] at hy
  rw [OuterTree.slope, abs_div, abs_of_pos h', div_le_iff₀ h']
  linarith only [hy,mul_le_mul_of_nonneg_left h (norm_nonneg (u-v))]

private theorem diameter (hR : 1 ≤ R) (hr : R/2 ≤ r) {u v x : E}
    (hu : ‖x - r • u‖ ≤ t) (hv : ‖x - r • v‖ ≤ t) : ‖u - v‖ ≤ 4*t/R := by
  have hR' := zero_lt_one.trans_le hR
  have h := norm_sub_le_norm_sub_add_norm_sub (r • u) x (r • v)
  rw [← smul_sub,norm_smul_of_nonneg (by linarith : 0 ≤ r),norm_sub_rev _ x] at h
  rw [le_div_iff₀ hR']
  linarith only [hu,hv,h,mul_le_mul_of_nonneg_right hr (norm_nonneg (u-v))]

private theorem sector (hR : 1 ≤ R) (hr : R/2 ≤ r) (ht : 0 ≤ t) (x : E)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hd : ∀ i ∈ s, ∀ j ∈ s, ‖θ i - θ j‖ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    (hx : ∀ i ∈ s, ‖x - r • θ i‖ ≤ t) : (s.card : ℝ) ≤ 1 + 32*t := by
  rcases s.eq_empty_or_nonempty with h₀|hs
  · rw [h₀,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨a,ha⟩ := (show s.Nonempty from hs)
  have hR' := zero_lt_one.trans_le hR
  let f (i : ι) := slope (θ a) (θ i)
  have h (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      1 / R ≤ 2 * |f i - f j| :=
    (hsep i hi j hj hij).trans (sub_le_slope (hθ a ha) (hθ i hi) (hθ j hj)
      (hd i hi a ha) (hd j hj a ha))
  have hinj : Set.InjOn f ↑s := by
    intro i hi j hj he
    by_contra hne
    have h' := h i hi j hj hne
    rw [he, sub_self, abs_zero, mul_zero] at h'
    exact not_le_of_gt (one_div_pos.mpr hR') h'
  obtain ⟨e,he,ho⟩ := OuterTree.ordered hs f hinj
  let u i := f (e i)
  have hu i : |u i| ≤ 2 * (4*t/R) :=
    (slope_upper (hθ _ (he.1 i)) (hθ a ha) (hd _ (he.1 i) _ ha)).trans
      (mul_le_mul_of_nonneg_left (diameter hR hr (hx _ (he.1 i)) (hx a ha)) (by norm_num))
  have hb : ∀ i ∈ range (s.card - 1), 1 / R ≤ 2 * (u (i+1) - u i) := by
    intro i hi
    have hlt := mem_range.mp hi
    have hne : e (i+1) ≠ e i := fun heq =>
      Nat.succ_ne_self i (he.2.1.injOn (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq)
    have h' := h _ (he.1 (i+1)) _ (he.1 i) hne
    rw [abs_of_nonneg (sub_nonneg.mpr (ho (Nat.le_succ i)))] at h'
    exact h'
  have hsum := sum_le_sum hb
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub,
    Nat.cast_sub (card_pos.mpr hs), Nat.cast_one] at hsum
  have hz : ((s.card : ℝ) - 1) * (1/R) ≤ 32*t/R := by
    rw [show 32*t/R = 8 * (4*t/R) by ring]
    linarith only [hsum,(abs_le.mp (hu 0)).1,(abs_le.mp (hu (s.card-1))).2]
  rw [← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right hR'] at hz
  linarith only [hz]

/-- For centers on the circle of radius r, chord separation controls
the number in any disk by a constant times one plus its radius. -/
theorem local_count : ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} {R r t : ℝ}
    {s : Finset ι} {θ : ι → E}, 1 ≤ R → R/2 ≤ r → 0 ≤ t → ∀ x : E,
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖) →
    (∀ i ∈ s, ‖x - r • θ i‖ ≤ t) → (s.card : ℝ) ≤ K * (1+t) := by
  obtain ⟨T,hT⟩ := OuterTree.partition
  refine ⟨((T.card : ℝ)+1)*32,by positivity,?_⟩
  intro ι R r t s θ hR hr ht x hθ hsep hx
  obtain ⟨parts,hs,hd,he⟩ := hT s θ hθ
  have hb (z : E) (hz : z ∈ T) : ((parts z).card : ℝ) ≤ 32 * (1+t) := by
    have hsub := hs z hz
    exact (sector hR hr ht x (fun i hi => hθ _ (hsub hi)) (hd z hz)
      (fun i hi j hj => hsep i (hsub hi) j (hsub hj)) (fun i hi => hx _ (hsub hi))).trans
        (by linarith)
  have he' := he (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he'
  rw [← he',mul_assoc]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end
end SedenionicHopf.DampTailPacking
