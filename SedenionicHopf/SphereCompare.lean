import SedenionicHopf.SphereWeighted
import SedenionicHopf.SphereAlong
import SedenionicHopf.OuterProjection

/-!
# The weighted inequality on a single packet

The majorant p is a bounded transverse function. It can be moved
through the orthogonal projection in the energy estimate. The proof
only needs almost-everywhere control of the original packet.
-/

namespace SedenionicHopf.SphereCompare

open MeasureTheory Filter EuclideanWirtinger OuterProjection SphereWindow
  HopfCapChart SphereWeighted
open OuterBudget (Bound)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Take the line comparison, the projection contraction, and the
reproducing bound with constants L, 1, C respectively. -/
theorem packet {R A L C : ℝ} {D : ℕ} {χ : E → ℝ} {θ y : E} {a F f : L²}
    (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (hC : 0 ≤ C)
    (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^Tube.order n * χ z ^ 2 ≤ L)
    (ha : ∀ᵐ x, ‖a x‖^2 ≤ C * TubeStability.average R a θ x)
    (hF : ∀ᵐ x, F x = (SphereLog.H D R A f (y,x) : ℂ))
    (hc : ∀ {p : E → ℝ} {K : ℝ}, Measurable p → (∀ x, 0 ≤ p x) → (∀ x, p x ≤ K) →
      (∀ x, p (transverse θ x) = p x) →
      (∫ x, p x * ‖project θ F x‖^2) ≤ ∫ x, p x * ‖F x‖^2)
    (hi : Integrable (fun x => weighted_log (Tube.order n) D R A f
      (TubeStability.average R a θ) (y,x))) :
    Bound volume (fun x => χ (scaled R y x)^2 * ‖a x‖^2 * ‖project θ F x‖^2)
      ((C*L) * ∫ x, weighted_log (Tube.order n) D R A f (TubeStability.average R a θ) (y,x)) := by
  obtain ⟨p,hp,hp0,⟨K,hK⟩,ht,hu,hv⟩ := SphereAlong.majorant hR hθ a hχ y
  have hj (g : L²) : Integrable (fun x => p x * ‖g x‖^2) :=
    (Lp.memLp g).norm.integrable_sq.bdd_mul hp.aestronglyMeasurable
      ⟨K, fun x => by rw [Real.norm_of_nonneg (hp0 x)]; exact hK x⟩
  have he := hc hp hp0 hK ht
  let u := fun x => χ (scaled R y x)^2 * ‖a x‖^2 * ‖project θ F x‖^2
  have hs : Measurable (fun x => χ (scaled R y x)) := by unfold scaled; fun_prop
  have hua : Measurable u := ((hs.pow_const (2:ℕ)).mul
    ((Lp.stronglyMeasurable a).measurable.norm.pow_const (2:ℕ))).mul
      ((Lp.stronglyMeasurable (project θ F)).measurable.norm.pow_const (2:ℕ))
  have hnn (x : E) : 0 ≤ u x := by unfold u; positivity
  have hl : ∀ᵐ x, u x ≤ C * (p x * ‖project θ F x‖^2) := by
    filter_upwards [ha] with x hx
    unfold u
    rw [← mul_assoc C]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu x) hC
  have hiu := ((hj (project θ F)).const_mul C).mono' hua.aestronglyMeasurable
    (hl.mono fun x hx => by rwa [Real.norm_of_nonneg (hnn x)])
  refine ⟨hiu, hnn, (integral_mono_ae hiu ((hj _).const_mul C) hl).trans ?_⟩
  rw [integral_const_mul, mul_assoc C L]
  apply mul_le_mul_of_nonneg_left _ hC
  refine he.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (hj F) (hi.const_mul L)
  filter_upwards [hF] with x hx
  rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,weighted_log]
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv x) (sq_nonneg _)

end
end SedenionicHopf.SphereCompare
