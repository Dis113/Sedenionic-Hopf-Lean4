import SedenionicHopf.PacketPacking
import SedenionicHopf.Packet
import SedenionicHopf.RestrictBands

/-!
# A maximal separated family of directions on the circle
-/

namespace SedenionicHopf.DampCoverNet

open MeasureTheory EuclideanWirtinger Metric Packet
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {R l j : ℝ}

/-- The net radius and separation can be taken equal. -/
theorem net (hR : 0 < R) :
    ∃ s : Finset E, (∀ θ ∈ s, ‖θ‖ = 1) ∧
      (∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖) ∧
      ∀ u : E, ‖u‖ = 1 → ∃ θ ∈ s, ‖u-θ‖ ≤ 1/R := by
  classical
  obtain ⟨N,_,hN⟩ := PacketPacking.bound (show 0 < 1/R by positivity) 1
  let S : Set ℕ := {n | ∃ s : Finset E, s.card = n ∧ (∀ θ ∈ s, ‖θ‖ = 1) ∧
                        ∀ θ ∈ s, ∀ φ ∈ s, θ ≠ φ → 1/R ≤ ‖θ-φ‖}
  have he : S.Nonempty := ⟨0, ∅, by simp⟩
  have hb : BddAbove S := by
    refine ⟨⌈N⌉₊, ?_⟩
    rintro n ⟨s, rfl, hs, ht⟩
    have h := hN s id ht 0
    simp only [id_eq,sub_zero] at h
    rw [Finset.filter_true_of_mem (fun i hi => (hs i hi).le)] at h
    exact Nat.cast_le.mp (h.trans (Nat.le_ceil N))
  obtain ⟨s,hs,hu,ht⟩ := Nat.sSup_mem he hb
  refine ⟨s,hu,ht,?_⟩
  intro u h
  by_contra! hn
  have hx : u ∉ s := fun hi => not_le.mpr (show 0 < 1/R by positivity)
    (by simpa using (hn u hi).le)
  have hm : (insert u s).card ∈ S := by
    refine ⟨insert u s,rfl,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact h
      · exact hu i hi
    · intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hk with rfl|hk'
      · exact (hik rfl).elim
      · exact (hn _ hk').le
      · rw [norm_sub_rev]; exact (hn _ hi').le
      · exact ht i hi' k hk' hik
  have hle := le_csSup hb hm
  rw [Finset.card_insert_of_not_mem hx, hs] at hle
  exact Nat.not_succ_le_self _ hle

/-- Every frequency admits a polar expression, including the origin. -/
theorem polar (ξ : E) : ∃ u : E, ‖u‖ = 1 ∧ ξ = ‖ξ‖ • u := by
  have hp (x : E) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases h : ξ = 0
  · obtain ⟨x,hx⟩ := exists_ne (0 : E)
    exact ⟨_,hp x hx,by simp [h]⟩
  exact ⟨_,hp ξ h,(smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm⟩

/-- Compare the natural band radius with the annular scale. -/
theorem radius (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2) (hj : 0 ≤ j) (ht : j ≤ R^2/2) :
    (1/2)*R ≤ l * Real.sqrt (R^2-j) ∧ l * Real.sqrt (R^2-j) ≤ 2*R := by
  have hp := zero_lt_one.trans_le hR
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hl)
    exact (Real.le_sqrt (by positivity) (by linarith)).mpr (by nlinarith)
  · exact mul_le_mul hu ((Real.sqrt_le_iff).mpr ⟨hp.le,by linarith⟩)
      (Real.sqrt_nonneg _) (by norm_num)

private theorem radial {r ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hr : (1/2)*R ≤ r) (ha : ρ^2 ≤ r^2) (hb : r^2 - ρ^2 ≤ 4) :
    ρ ≤ r ∧ r-ρ ≤ 8/R := by
  have ht : ρ ≤ r := le_of_sq_le_sq ha ((by positivity : 0 ≤ (1/2)*R).trans hr)
  refine ⟨ht,(le_div_iff₀ hR).mpr ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hr.trans (le_add_of_nonneg_right hρ))
    (sub_nonneg.mpr ht)
  nlinarith only [hm,hb]

/-- The first order angular error is transverse. Its radial component
is quadratic and therefore of the same size as the band thickness. -/
private theorem close {r : ℝ} {ξ u θ : E} (hR : 0 < R)
    (hu : ‖u‖ = 1) (ht : ‖θ‖ = 1) (hx : ξ = ‖ξ‖ • u)
    (hd : ‖u-θ‖ ≤ 1/R) (hr : r ≤ 2*R)
    (ha : ‖ξ‖ ≤ r) (hb : r-‖ξ‖ ≤ 8/R) : ξ ∈ cap R r 9 θ := by
  have he : 1 - ⟪u,θ⟫ = ‖u-θ‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real,hu,ht]
    ring
  have h1 : ‖ξ‖ * (1 - ⟪u,θ⟫) ≤ 1 / R := by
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
    rw [← add_div,show (8:ℝ)+1=9 by norm_num] at hm
    exact abs_le.mpr ⟨by linarith only [hm],by linarith only [ha,h2,
      (show (0:ℝ) ≤ 9 / R by positivity)]⟩
  · have hj := abs_real_inner_le_norm (u-θ) (J θ)
    rw [inner_sub_left,(ComplexStructure.canonical 1).inner_self_J,
      sub_zero,J,ComplexStructure.norm_J,ht,mul_one] at hj
    rw [hx,real_inner_smul_left,abs_mul,abs_norm]
    refine (mul_le_mul (ha.trans hr) (hj.trans hd) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,mul_one_div,div_self hR.ne']
    norm_num

theorem band (hR : 1 ≤ R) (hl : 1 ≤ l) (hu : l ≤ 2)
    (hj : 0 ≤ j) (ht : j ≤ R^2/2)
    (s : Finset E) (hs : ∀ θ ∈ s, ‖θ‖ = 1)
    (hn : ∀ u : E, ‖u‖ = 1 → ∃ θ ∈ s, ‖u-θ‖ ≤ 1/R)
    (ξ : E) (hξ : ξ ∈ RestrictBands.thin R l j) :
    ∃ θ ∈ s, ξ ∈ cap R (l * Real.sqrt (R^2-j)) 9 θ := by
  have h := zero_lt_one.trans_le hR
  have h' := zero_lt_one.trans_le hl
  have he : (l * Real.sqrt (R^2-j))^2 = (R^2-j)*l^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith),mul_comm]
  obtain ⟨ha,hb⟩ := hξ
  have h1 := (div_le_iff₀ (by positivity : 0 < l^2)).mp
    (show ‖ξ‖^2 / l^2 ≤ R^2 - j by linarith)
  have h2 := (lt_div_iff₀ (by positivity : 0 < l^2)).mp
    (show R^2-j-1 < ‖ξ‖^2 / l^2 by linarith)
  obtain ⟨hu',hv⟩ := radius hR hl hu hj ht
  obtain ⟨ha',hb'⟩ := radial h (norm_nonneg ξ) hu' (h1.trans_eq he.symm)
    (by nlinarith only [h2,he,pow_le_pow_left₀ h'.le hu 2])
  obtain ⟨u,hu'',hx⟩ := polar ξ
  obtain ⟨θ,hθ,hd⟩ := hn u hu''
  exact ⟨θ,hθ,close h hu'' (hs θ hθ) hx hd hv ha' hb'⟩

end
end SedenionicHopf.DampCoverNet
