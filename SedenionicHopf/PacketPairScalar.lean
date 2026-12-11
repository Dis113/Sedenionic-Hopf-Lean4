import SedenionicHopf.BargmannInput

/-!
# Two possible positions on a pair of planar annuli

On adding the squared-radius constraints, the transverse coordinate
is fixed up to sign and an error independent of the radius. Subtracting
them controls the coordinate along the sum of the two inputs.
-/

namespace SedenionicHopf.PacketPairScalar

private theorem root_bound {b d E : ℝ} (hb : 0 ≤ b) (h : |b^2 - d| ≤ E) :
    (b - Real.sqrt d)^2 ≤ E := by
  rcases le_total d 0 with hd | hd
  · rw [Real.sqrt_eq_zero_of_nonpos hd, sub_zero]
    linarith only [hd, (abs_le.mp h).2]
  have hy := Real.sqrt_nonneg d
  have hy' := Real.sq_sqrt hd
  rcases le_total b (Real.sqrt d) with h' | h'
  · nlinarith only [(abs_le.mp h).1, hy', mul_nonneg hb (sub_nonneg.mpr h')]
  · nlinarith only [(abs_le.mp h).2, hy', mul_nonneg hy (sub_nonneg.mpr h')]

theorem positions {q r E t b : ℝ} (hq : 1 ≤ q)
    (h : |t^2 + b^2 - r^2| ≤ E) (h' : |(q-t)^2 + b^2 - r^2| ≤ E) :
    (t-q/2)^2 + (b - Real.sqrt (r^2 - q^2/4))^2 ≤ E + 2*E^2 ∨
    (t-q/2)^2 + (b - -Real.sqrt (r^2 - q^2/4))^2 ≤ E + 2*E^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_le.mp h'
  have ht : |t-q/2| ≤ E := by
    have hy : |q*(t-q/2)| ≤ E := by
      rw [abs_le]
      constructor <;> linarith only [hl,hu,hl',hu']
    rw [abs_mul, abs_of_pos (show 0 < q by linarith)] at hy
    exact (le_mul_of_one_le_left (abs_nonneg _) hq).trans hy
  have ht' : (t-q/2)^2 ≤ E^2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hd : abs (|b|^2 - (r^2 - q^2/4)) ≤ E + E^2 := by
    rw [sq_abs, abs_le]
    constructor <;> linarith only [hl,hu,hl',hu',ht',sq_nonneg E,sq_nonneg (t-q/2)]
  have hb := root_bound (abs_nonneg b) hd
  rcases le_total 0 b with h0 | h0
  · left
    rw [abs_of_nonneg h0] at hb
    linarith only [hb,ht']
  · right
    rw [abs_of_nonpos h0] at hb
    linarith only [hb,ht']

end SedenionicHopf.PacketPairScalar
