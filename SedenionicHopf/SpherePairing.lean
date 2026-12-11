import SedenionicHopf.SphereContinuity
import SedenionicHopf.SphereHeightContinuity

/-!
# The actual translated pairing in Theorem 20.19

Convergence in L² gives simultaneous a.e. convergence of all projected
heights on a subsequence. Domination by the fixed sum of |f| |aᵢ|
then gives continuity of the inner integrals, both before and after
taking absolute values. No joint evaluation map for L² is assumed.
-/

namespace SedenionicHopf.SpherePairing

open MeasureTheory EuclideanWirtinger Finset Filter SphereWindow SphereClip
  SphereLog OuterProjection
open scoped Topology ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n D : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def term (R : ℝ) (χ : E → ℝ) (f : L²) (s : Finset ι) (θ : ι → E)
    (a : ι → L²) (F : E → L²) (y x : E) : ℂ :=
  (χ (scaled R y x)^2) • (f x * conj (damp s θ a (F y) x))

variable {R A C : ℝ} {s : Finset ι} {θ : ι → Source n} {χ : Source n → ℝ}
  {f : Lp ℂ 2 (volume : Measure (Source n))}
  {F : Source n → Lp ℂ 2 (volume : Measure (Source n))}

theorem norm_term (R : ℝ) (χ : E → ℝ) (f : L²) (s : Finset ι) (θ : ι → E)
    (a : ι → L²) (F : E → L²) (y x : E) :
    ‖term R χ f s θ a F y x‖ = χ (scaled R y x)^2 * ‖f x‖ * ‖damp s θ a (F y) x‖ := by
  rw [term, norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_mul, RCLike.norm_conj, mul_assoc]

theorem measurable_term (hm : Continuous χ) (R : ℝ) (f : L²) (s : Finset ι)
    (θ : ι → E) (a : ι → L²) (F : E → L²) (y : E) :
    Measurable (term R χ f s θ a F y) := by
  have hc := hm.measurable.comp (show Continuous (scaled R y) by unfold scaled; fun_prop).measurable
  exact (hc.pow_const (2 : ℕ)).smul ((Lp.stronglyMeasurable f).measurable.mul
    (Complex.continuous_conj.measurable.comp (measurable_damp s θ a (F y))))

private theorem majorant (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hχ : ∀ z, χ z^2 ≤ C) (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ))
    (a : ι → L²) (y : E) :
    ∀ᵐ x, ‖term R χ f s θ a F y x‖ ≤ C * (∑ i ∈ s, ‖f x‖ * ‖a i x‖) := by
  have ha : ∀ᵐ x, ∀ i ∈ s, ‖Complex.exp (-2 * project (θ i) (F y) x)‖ = Real.exp (-H D R A f (y,x)) :=
    (ae_ball_iff s.countable_toSet).mpr fun i hi =>
      norm_exp_project_ae (norm_ne_zero_iff.mp (by rw [hθ i hi]; norm_num)) (hF y)
  filter_upwards [ha] with x hx
  have hd : ‖damp s θ a (F y) x‖ ≤ ∑ i ∈ s, ‖a i x‖ := by
    unfold damp
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, hx i hi]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (SphereHeight.nonneg _ _ _)))
  rw [norm_term, ← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hχ _) (norm_nonneg _)) hd (norm_nonneg _)
    (mul_nonneg ((sq_nonneg _).trans (hχ 0)) (norm_nonneg _))

private theorem dominated (C : ℝ) (f : L²) (s : Finset ι) (a : ι → L²) :
    Integrable (fun x => C * ∑ i ∈ s, ‖f x‖ * ‖a i x‖) :=
  (integrable_finset_sum s fun i _ =>
    (Lp.memLp f).norm.integrable_mul (Lp.memLp (a i)).norm).const_mul C

theorem integrable_term (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hm : Continuous χ)
    (hχ : ∀ z, χ z^2 ≤ C) (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ))
    (a : ι → L²) (y : E) : Integrable (term R χ f s θ a F y) :=
  (dominated C f s a).mono' (measurable_term hm R f s θ a F y).aestronglyMeasurable
    (majorant hθ hχ hF a y)

/-- Apply to the identity or the norm to integrate the translated test. -/
theorem continuous_row (hR : 0 < R) (hA : 0 < A) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hm : Continuous χ) (hχ : ∀ z, χ z^2 ≤ C)
    (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ)) (a : ι → L²)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : ℂ → G} (hg : Continuous g) (hg' : ∀ z, ‖g z‖ = ‖z‖) :
    Continuous (fun y => ∫ x, g (term R χ f s θ a F y x)) := by
  have hc := SphereHeightContinuity.continuous_height hR hA hF
  apply continuous_iff_seqContinuous.mpr
  intro u y hu
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨φ, hφ, hp⟩ := SphereContinuity.damp_subsequence s θ ((hc.tendsto y).comp (hu.comp hv))
  let z : ℕ → E := fun k => u (v (φ k))
  have hz : Tendsto z atTop (𝓝 y) := (hu.comp hv).comp hφ.tendsto_atTop
  refine ⟨φ, tendsto_integral_of_dominated_convergence
    (F := fun k x => g (term R χ f s θ a F (z k) x)) (f := fun x => g (term R χ f s θ a F y x))
    _ ?_ (dominated C f s a) ?_ ?_⟩
  · exact fun k => hg.comp_aestronglyMeasurable
      (measurable_term hm R f s θ a F (z k)).aestronglyMeasurable
  · intro k
    filter_upwards [majorant hθ hχ hF a (z k)] with x hx
    rwa [hg']
  · filter_upwards [hp] with x hx
    have hw : Continuous (fun t => χ (scaled R t x)) := by unfold scaled; fun_prop
    exact (hg.tendsto _).comp ((((hw.tendsto y).comp hz).pow 2).smul
      (tendsto_const_nhds.mul (Complex.continuous_conj.tendsto _ |>.comp (hx a))))

end
end SedenionicHopf.SpherePairing
