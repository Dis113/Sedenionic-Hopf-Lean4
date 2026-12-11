import SedenionicHopf.HopfCapChart
import SedenionicHopf.DampCoverNet

/-!
# A covering of the full thin band by caps

Only the angular covering radius enters the argument.
-/

namespace SedenionicHopf.HopfCapBand

open EuclideanWirtinger HopfCapChart
open scoped Real RealInnerProductSpace

noncomputable section

variable {n : ℕ} {R l j : ℝ}

local notation "E" => Source n

open private DampCoverNet.radial from SedenionicHopf.DampCoverNet

/-- Every frequency admits a polar expression, including the origin. -/
theorem polar [NeZero n] (ξ : E) : ∃ u : E, ‖u‖ = 1 ∧ ξ = ‖ξ‖ • u := by
  have hp (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases h : ξ = 0
  · obtain ⟨x,hx⟩ := exists_ne (0 : E)
    exact ⟨_,hp x hx,by simp [h]⟩
  exact ⟨_,hp ξ h,(smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm⟩

/-- The first order angular error is transverse. Its radial component
is quadratic and therefore of the same size as the band thickness. -/
private theorem close {r : ℝ} {ξ u θ : E} (hR : 0 < R)
    (hu : ‖u‖ = 1) (ht : ‖θ‖ = 1) (hx : ξ = ‖ξ‖ • u)
    (hd : ‖u-θ‖ ≤ 2/R) (hr : r ≤ 2*R)
    (ha : ‖ξ‖ ≤ r) (hb : r-‖ξ‖ ≤ 8/R) : ξ ∈ cap R r 12 θ := by
  have he : 1 - ⟪u,θ⟫ = ‖u-θ‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real,hu,ht]
    ring
  have h1 : ‖ξ‖ * (1 - ⟪u,θ⟫) ≤ 4 / R := by
    rw [he]
    refine (mul_le_mul (ha.trans hr)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  have h2 : 0 ≤ ‖ξ‖ * (1 - ⟪u,θ⟫) := by rw [he]; positivity
  constructor
  · rw [hx,real_inner_smul_left]
    have hm := add_le_add hb h1
    rw [← add_div,show (8:ℝ)+4=12 by norm_num] at hm
    exact abs_le.mpr ⟨by linarith only [hm],by linarith only [ha,h2,
      (show (0:ℝ) ≤ 12 / R by positivity)]⟩
  · have ht' : transverse θ (u - θ) = transverse θ u := by
      rw [transverse,inner_sub_left,real_inner_self_eq_norm_sq,ht,one_pow,sub_smul,one_smul,
        transverse]
      abel
    have ht'' := (transverse_bound ht _).trans hd
    rw [ht'] at ht''
    rw [hx,real_inner_smul_left,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    refine (mul_le_mul (ha.trans hr) ht'' (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,mul_div_cancel₀ _ hR.ne']
    norm_num

theorem band [NeZero n] {ι : Type} (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    (hj : 0 ≤ j) (ht : j ≤ R^2/2)
    (s : Finset ι) (θ : ι → E) (hs : ∀ i ∈ s, ‖θ i‖ = 1)
    (hn : ∀ u : E, ‖u‖ = 1 → ∃ i ∈ s, ‖u-θ i‖ ≤ 2/R)
    (ξ : E) (hξ : ξ ∈ SliceBands.thin R l j) :
    ∃ i ∈ s, ξ ∈ cap R (l * Real.sqrt (R^2-j)) 12 (θ i) := by
  have h := zero_lt_one.trans_le hR
  have h' := zero_lt_one.trans_le hl
  have he : (l * Real.sqrt (R^2-j))^2 = (R^2-j)*l^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith),mul_comm]
  obtain ⟨ha,hb⟩ := hξ
  have h1 := (div_le_iff₀ (by positivity : 0 < l^2)).mp
    (show ‖ξ‖^2 / l^2 ≤ R^2 - j by linarith)
  have h2 := (lt_div_iff₀ (by positivity : 0 < l^2)).mp
    (show R^2-j-1 < ‖ξ‖^2 / l^2 by linarith)
  obtain ⟨hu',hv⟩ := DampCoverNet.radius hR hl hu hj ht
  obtain ⟨ha',hb'⟩ := DampCoverNet.radial h (norm_nonneg ξ) hu' (h1.trans_eq he.symm)
    (by nlinarith only [h2,he,pow_le_pow_left₀ h'.le hu 2])
  obtain ⟨u,hu'',hx⟩ := polar ξ
  obtain ⟨θ,hθ,hd⟩ := hn u hu''
  exact ⟨θ,hθ,close h hu'' (hs θ hθ) hx hd hv ha' hb'⟩

end
end SedenionicHopf.HopfCapBand
