import SedenionicHopf.RestrictIntegral

/-!
# Adjusting the planar shell parameters on an affine slice

Write t for the squared normal distance divided by λ². A simultaneous
translation of the squared radius, index and exterior offset leaves
both regions unchanged. This keeps even the last shell inside the
range of the planar theorem.
-/

namespace SedenionicHopf.SliceRadius

/-- Slicing at normal distance at most R/4 costs at most a factor two
in the coefficient of the squared L¹ norm. -/
theorem adjust {R j L t : ℝ} (hR : 20 ≤ R) (hj : 0 ≤ j) (hj' : j ≤ R^2/2)
    (hL : 20 ≤ L) (hL' : L ≤ R^2/8) (ht : 0 ≤ t) (ht' : t ≤ R^2/16) :
    ∃ r i b : ℝ, 10 ≤ r ∧ 0 ≤ i ∧ i ≤ r^2/2 ∧ 20 ≤ b ∧ b ≤ r^2/4 ∧
      r^2-i = R^2-t-j ∧ r^2+b = R^2-t+L ∧
      640000 * Real.sqrt (1+i+b) / r ≤ 1280000 * Real.sqrt (1+j+L) / R := by
  let u := max 0 (2*j-R^2+t)
  have hu : 0 ≤ u := le_max_left _ _
  have huv : u ≤ t := max_le ht (by linarith only [hj'])
  have huj : u ≤ j := max_le hj (by linarith only [hj',ht',sq_nonneg R])
  have hw : 2*j-R^2+t ≤ u := le_max_right _ _
  have hr : 0 < R := by linarith
  let r := Real.sqrt (R^2-t-u)
  have he : r^2 = R^2-t-u := Real.sq_sqrt (by linarith only [ht',huv,sq_nonneg R])
  have hb : R/2 ≤ r := le_of_sq_le_sq
    (by linarith only [he,ht',huv,sq_nonneg R]) (Real.sqrt_nonneg _)
  have hp : 0 < r := by linarith
  refine ⟨r,j-u,L+u,by linarith,sub_nonneg.mpr huj,by linarith only [he,hw],
    by linarith,by linarith only [he,hL',huv,ht',sq_nonneg R],
    by linarith only [he],by linarith only [he],?_⟩
  rw [show 1+(j-u)+(L+u) = 1+j+L by ring, div_le_div_iff₀ hp hr]
  linarith only [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (1+j+L))]

end SedenionicHopf.SliceRadius
