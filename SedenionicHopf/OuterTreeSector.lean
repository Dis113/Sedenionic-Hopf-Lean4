import SedenionicHopf.OuterTreeLevels
import SedenionicHopf.PacketChart
import Mathlib.Data.Nat.Log

/-!
# Angular order and the length of the tree in Lemma 20.18

In a sector of chordal diameter one, projection onto the first direction
is bounded below by one half. The ratio of the two orthogonal coordinates
therefore orders the sector. A half-plane test in this coordinate is the
sign of an affine function, including at the endpoints of the half-plane.
-/

namespace SedenionicHopf.OuterTree

open EuclideanWirtinger Packet
open scoped RealInnerProductSpace

noncomputable section

def slope (v u : Source 1) : ℝ := ⟪u, J v⟫ / ⟪u, v⟫

variable {u v w : Source 1}

private theorem coord (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hd : ‖u - v‖ ≤ 1) :
    1 / 2 ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [norm_sub_sq_real, hu, hv] at h
  exact ⟨by linarith, by simpa [hu, hv] using real_inner_le_norm u v⟩

theorem abs_slope_le (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hd : ‖u - v‖ ≤ 1) :
    |slope v u| ≤ 2 := by
  have h := (coord hv hu hd).1
  have h' : 0 < ⟪u, v⟫ := by linarith
  have hy : |⟪u, J v⟫| ≤ 1 := by
    simpa only [hu, J.norm_map, hv, mul_one] using abs_real_inner_le_norm u (J v)
  rw [slope, abs_div, abs_of_pos h', div_le_iff₀ h']
  linarith

private theorem normalize (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hd : ‖u - v‖ ≤ 1) :
    ⟪u, v⟫⁻¹ • u = v + slope v u • J v := by
  have h : 0 < ⟪u, v⟫ := by linarith [(coord hv hu hd).1]
  conv_lhs => rhs; rw [← PacketChart.expand v hv u]
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h.ne', one_smul, slope, div_eq_inv_mul]

/-- Chord separation gives slope separation without trigonometric estimates. -/
theorem sub_le_slope (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hdu : ‖u - v‖ ≤ 1) (hdw : ‖w - v‖ ≤ 1) :
    ‖u - w‖ ≤ 2 * |slope v u - slope v w| := by
  obtain ⟨hu₁, hu₂⟩ := coord hv hu hdu
  have ha : 0 < ⟪u, v⟫ := by linarith
  have hb : 0 < ⟪w, v⟫ := by linarith [(coord hv hw hdw).1]
  let a := ⟪u, v⟫⁻¹
  let b := ⟪w, v⟫⁻¹
  have ha' : 1 ≤ a := one_le_inv₀ ha |>.mpr hu₂
  have hb' : 0 ≤ b := inv_nonneg.mpr hb.le
  have hh : ‖a • u - b • w‖ = |slope v u - slope v w| := by
    rw [normalize hv hu hdu, normalize hv hw hdw, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs, J.norm_map, hv, mul_one]
  have h := abs_norm_sub_norm_le (a • u) (b • w)
  rw [hh, norm_smul_of_nonneg (zero_le_one.trans ha'), norm_smul_of_nonneg hb', hu, hw,
    mul_one, mul_one] at h
  calc
    _ ≤ a * ‖u - w‖ := le_mul_of_one_le_left (norm_nonneg _) ha'
    _ = ‖a • u - a • w‖ := by rw [← smul_sub, norm_smul_of_nonneg (zero_le_one.trans ha')]
    _ ≤ ‖a • u - b • w‖ + ‖b • w - a • w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [hh, ← sub_smul, norm_smul, Real.norm_eq_abs, hw, abs_sub_comm b a]; linarith

theorem oneChange_sector {m : ℕ} (θ : ℕ → Source 1) (hv : ‖v‖ = 1)
    (hθ : ∀ i < 2 ^ m, ‖θ i‖ = 1) (hd : ∀ i < 2 ^ m, ‖θ i - v‖ ≤ 1)
    (ho : MonotoneOn (fun i => slope v (θ i)) (Set.Iio (2 ^ m))) (ξ : Source 1) :
    OneChange m (fun i => 0 < ⟪ξ, θ i⟫) := by
  have he (i : ℕ) (hi : i < 2 ^ m) :
      0 < ⟪ξ, θ i⟫ ↔ 0 < ⟪ξ, v⟫ + slope v (θ i) * ⟪ξ, J v⟫ := by
    have h : 0 < ⟪θ i, v⟫ := by linarith [(coord hv (hθ i hi) (hd i hi)).1]
    rw [← real_inner_smul_right, ← inner_add_right, ← normalize hv (hθ i hi) (hd i hi),
      real_inner_smul_right, mul_pos_iff_of_pos_left (inv_pos.mpr h)]
  rcases le_total 0 ⟪ξ, J v⟫ with h|h
  · apply oneChange_of_monotone
    intro i hi j hj hij hpos
    exact (he j hj).mpr (((he i hi).mp hpos).trans_le
      (add_le_add_left (mul_le_mul_of_nonneg_right (ho hi hj hij) h) _))
  · apply oneChange_of_antitone
    intro i hi j hj hij hpos
    exact (he i hi).mpr (((he j hj).mp hpos).trans_le
      (add_le_add_left (mul_le_mul_of_nonpos_right (ho hi hj hij) h) _))

/-- Constant for the number of levels when there are at most `K * R` packets. -/
def levelCost (K : ℝ) : ℝ := (2 + Real.log K / Real.log 2) / Real.log 2

theorem levelCost_pos {K : ℝ} (hK : 1 ≤ K) : 0 < levelCost K := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_nonneg hK
  unfold levelCost
  positivity

theorem levels_le {n : ℕ} {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hn : (n : ℝ) ≤ K * R) :
    (Nat.clog 2 n : ℝ) + 1 ≤ levelCost K * Real.log (2 * R) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 2 * R by linarith)
  have hb : Real.log K ≤ Real.log K / Real.log 2 * Real.log (2 * R) := by
    exact (div_mul_cancel₀ _ h₂.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hl (div_nonneg (Real.log_nonneg hK) h₂.le))
  rw [levelCost, div_mul_eq_mul_div, le_div_iff₀ h₂, add_mul]
  cases he : Nat.clog 2 n with
  | zero =>
    rw [Nat.cast_zero]
    linarith only [h₂, hl, hb, Real.log_nonneg hK]
  | succ k =>
    have hk : 2 ^ k < n := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mpr (by omega)
    have hk' : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hk.le
    have hp := Real.log_le_log (by positivity) (hk'.trans hn)
    rw [Real.log_pow, Real.log_mul (by linarith : K ≠ 0) (by linarith : R ≠ 0)] at hp
    have hlog := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : R ≠ 0)
    rw [Nat.cast_succ]
    linarith only [hp, hl, hb, hlog]

end

end SedenionicHopf.OuterTree
