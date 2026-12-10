import SedenionicHopf.Chapter20MeanDeficit
import SedenionicHopf.BallAverages

/-!
# The translated-ball projective capacity in Chapter 20

We take the supremum over centers before the upper limit in the radius,
and only then take the supremum over entire contractive maps. The averaging
argument needs a single radius at which the deficit bound is uniform in the
map and the center. No optimizer or convergence of maximizing maps is used.
-/

namespace SedenionicHopf.ProjectiveCapacity

open Filter Metric MeasureTheory
open EuclideanWirtinger UniformProjectiveChart ProjectiveMetric BallAverages

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ}

/-- The energy is the intrinsic normalized trace of the projective metric. -/
def energy (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))) (x : Source n) : ℝ :=
  1 - projectiveDeficit f x

theorem energy_nonneg (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (x : Source n) : 0 ≤ energy f x := by
  rw [energy, projectiveDeficit, sub_sub_cancel, HermitianTraceBound.energyDensity]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    DirectionalFubiniStudy.directionalMetric_nonneg _ _ _) (Nat.cast_nonneg _)

theorem energy_le_one {f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))}
    {x : Source n} (hf : HasContractiveMetricAt f x) : energy f x ≤ 1 :=
  sub_le_self _ (projectiveDeficit_nonneg hf)

/-- The mean deficit on the ball of radius L centered at x. -/
def meanDeficitAt (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (x : Source n) (L : ℝ) : ℝ :=
  (∫ y in ball x L, projectiveDeficit f y) / volume.real (ball x L)

theorem meanDeficitAt_zero (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (L : ℝ) : meanDeficitAt f 0 L = Chapter20MeanDeficit.meanDeficit f L := rfl

/-- Supremum of actual translated energy averages at the prescribed radius. -/
def maximalAverage (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (R : ℝ) : ℝ :=
  ⨆ c : Source n, (∫ y in ball c R, energy f y) / volume.real (ball c R)

/-- The projective capacity with the order of quantifiers of the manuscript. -/
def capacity (n d : ℕ) : ℝ :=
  ⨆ f : {f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)) //
    ∀ x, HasContractiveMetricAt f x}, limsup (maximalAverage f.val) atTop

theorem maximalAverage_nonneg (f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (R : ℝ) : 0 ≤ maximalAverage f R :=
  Real.iSup_nonneg fun _ => div_nonneg (integral_nonneg (energy_nonneg f)) measureReal_nonneg

theorem capacity_nonneg (n d : ℕ) : 0 ≤ capacity n d := by
  apply Real.iSup_nonneg
  intro f
  unfold limsup limsSup
  apply Real.sInf_nonneg
  intro b hb
  have he : ∀ᶠ R in atTop, maximalAverage f.val R ≤ b := hb
  obtain ⟨R, hR⟩ := he.exists
  exact (maximalAverage_nonneg f.val R).trans hR

/-- A mean deficit bound at one radius controls the upper limit for an
individual map, with the center allowed to vary with the radius. -/
theorem limsup_maximalAverage_le [NeZero n]
    {f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d))}
    (hf : ∀ y, HasContractiveMetricAt f y) {δ L : ℝ} (hL : 0 < L)
    (hloc : ∀ x : Source n, δ ≤ meanDeficitAt f x L) :
    limsup (maximalAverage f) atTop ≤ 1 - δ := by
  have he : Measurable (energy f) :=
    measurable_const.sub (continuous_projectiveDeficit
      (fun x => (hf x).hasHolomorphicLiftAt)).measurable
  have hi (x : Source n) :
      δ * volume.real (ball (0 : Source n) L) ≤ ∫ y in ball x L, (1 - energy f y) := by
    have h := (le_div_iff₀ (volume_real_ball_pos x hL)).mp (hloc x)
    rw [volume_real_ball_eq x hL.le] at h
    simp only [energy, sub_sub_cancel, volume_real_ball_eq (0 : Source n) hL.le]
    exact h
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (maximalAverage_nonneg f))
  filter_upwards [uniform_energy_upper_bound he (energy_nonneg f)
    (fun x => energy_le_one (hf x)) hL δ hi hε] with R hR
  exact ciSup_le hR

/-- The supremum over the maps preserves a uniform local deficit lower bound. -/
theorem capacity_le_of_mean_deficit (n d : ℕ) [NeZero n] {δ L : ℝ}
    (hδ : δ ≤ 1) (hL : 0 < L)
    (hloc : ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
      (∀ y, HasContractiveMetricAt f y) → ∀ x : Source n, δ ≤ meanDeficitAt f x L) :
    capacity n d ≤ 1 - δ :=
  Real.iSup_le (fun f => limsup_maximalAverage_le f.property hL (hloc f.val f.property))
    (sub_nonneg.mpr hδ)

theorem capacity_le_one (n d : ℕ) [NeZero n] : capacity n d ≤ 1 := by
  have h := capacity_le_of_mean_deficit n d (δ := 0) zero_le_one (L := 1) zero_lt_one
    (fun f hf _ => div_nonneg
      (integral_nonneg (fun y => projectiveDeficit_nonneg (hf y))) measureReal_nonneg)
  simpa using h

/-- The final averaging and logarithm step of Theorem 20.5. -/
theorem capacity_le_of_local (n d : ℕ) [NeZero n] {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (hloc : ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
      (∀ y, HasContractiveMetricAt f y) → ∀ x : Source n,
        Real.exp (-A) ≤ meanDeficitAt f x L) :
    0 < 1 - capacity n d ∧ -Real.log (1 - capacity n d) ≤ A := by
  have hcap := capacity_le_of_mean_deficit n d
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)) hL hloc
  have hgap : Real.exp (-A) ≤ 1 - capacity n d := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hgap
  rw [Real.log_exp] at hlog
  exact ⟨(Real.exp_pos _).trans_le hgap, by linarith⟩

end

end SedenionicHopf.ProjectiveCapacity
