import SedenionicHopf.SliceFrames
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform areas of the planar sections

A section by a plane near the given frequency contains a fixed scaled
product ball. Every section lies in a product ball centered at the
orthogonal projection. Both area estimates use the product volume.
-/

namespace SedenionicHopf.SliceVolume

open MeasureTheory EuclideanWirtinger Metric SliceFrames

noncomputable section

variable {n : ℕ}

/-- The allowed offsets within a plane for the displacement ball. -/
def sectionSet (a : Frame n) (R : ℝ) (ξ : Source n) : Set (ℝ × ℝ) :=
  {z | ξ - a.T z ∈ ball 0 (R/4)}

theorem measurable (a : Frame n) (R : ℝ) (ξ : Source n) :
    MeasurableSet (sectionSet a R ξ) :=
  (isOpen_ball.preimage (continuous_const.sub a.T.continuous_of_finiteDimensional)).measurableSet

def C : ℝ := volume.real (ball (0 : ℝ × ℝ) 1)

def c : ℝ := volume.real (ball (0 : ℝ × ℝ) (1/10))

private theorem positive {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball (0 : ℝ × ℝ) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne

theorem C_pos : 0 < C := positive zero_lt_one

theorem c_pos : 0 < c := positive (by norm_num)

private theorem scale (p : ℝ × ℝ) {R : ℝ} (hr : 0 < R) (r : ℝ) :
    volume.real (ball p (R * r)) = volume.real (ball (0 : ℝ × ℝ) r) * R^2 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by norm_num [Module.finrank_prod]
  rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume p hr, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_comm, measureReal_def]

private theorem outer (a : Frame n) {R : ℝ} (hr : 0 < R) (ξ : Source n) :
    ∃ p, sectionSet a R ξ ⊆ ball p R := by
  obtain ⟨p, hp⟩ := a.center ξ
  refine ⟨p, fun z hz => ?_⟩
  have h := hp (p-z)
  rw [sub_right_comm p z p, sub_self, zero_sub, map_neg, ← sub_eq_add_neg] at h
  have hb := pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le 2
  rw [mem_ball, dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff]
  have h' : (p-z).1^2 + (p-z).2^2 < R^2 := by
    linarith only [h, hb, sq_nonneg ‖ξ - a.T p‖, sq_pos_of_pos hr]
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 hr.le (by
      rw [Real.norm_eq_abs, sq_abs]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h')
  · exact lt_of_pow_lt_pow_left₀ 2 hr.le (by
      rw [Real.norm_eq_abs, sq_abs]
      exact lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) h')

theorem finite (a : Frame n) {R : ℝ} (hr : 0 < R) (ξ : Source n) :
    volume (sectionSet a R ξ) < ⊤ := by
  obtain ⟨p, hp⟩ := outer a hr ξ
  exact (measure_mono hp).trans_lt measure_ball_lt_top

theorem upper (a : Frame n) {R : ℝ} (hr : 0 < R) (ξ : Source n) :
    volume.real (sectionSet a R ξ) ≤ C * R^2 := by
  obtain ⟨p, hp⟩ := outer a hr ξ
  refine (measureReal_mono hp measure_ball_lt_top.ne).trans_eq ?_
  simpa only [mul_one, C] using scale p hr 1

theorem lower (a : Frame n) {R : ℝ} (hr : 0 < R) (ξ : Source n)
    (hξ : ‖ξ‖ ≤ 3*R) (hp : ∃ p, ‖ξ - a.T p‖ ≤ ‖ξ‖/100) :
    c * R^2 ≤ volume.real (sectionSet a R ξ) := by
  obtain ⟨p, hp⟩ := hp
  rw [c, ← scale p hr]
  refine measureReal_mono ?_ (finite a hr ξ).ne
  intro z hz
  rw [mem_ball, dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff] at hz
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hz.1.le 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  have hu : ‖a.T (p-z)‖ ≤ R/5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [a.norm_sq]
    linarith only [h₁,h₂,sq_nonneg R]
  apply mem_ball_zero_iff.mpr
  rw [map_sub] at hu
  linarith only [norm_sub_le_norm_sub_add_norm_sub ξ (a.T p) (a.T z), hu, hξ, hp, hr]

end
end SedenionicHopf.SliceVolume
