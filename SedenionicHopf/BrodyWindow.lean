import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! The signed-window upper bound in the proof of Theorem 20.5, equation (20.9). -/

open MeasureTheory

namespace SedenionicHopf.Brody

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The signed planar integral is bounded by the mass of the normalized Gaussian plus the
local overlap error. The test `a` already includes the spatial rescaling. -/
theorem gaussian_window_upper {U : Set Plane} (hU : MeasurableSet U)
    (hbounded : Bornology.IsBounded U) {a : Plane → ℝ} {H : Plane × Plane → ℝ}
    (hcont : ContinuousOn (fun z : Plane × Plane => a (z.1 - z.2) * H z)
      (closure U ×ˢ closure U))
    {R ε a₀ : ℝ} (hε : 0 ≤ ε) (ha₀ : 0 ≤ a₀)
    (hnear : ∀ v : Plane, ‖v‖ ≤ R → a v ≤ a₀)
    (hfar : ∀ v : Plane, R < ‖v‖ → a v ≤ 0)
    (hpos : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ H (x, y))
    (hoverlap : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ R →
      H (x, y) ≤ Real.exp (-Real.pi * ‖x - y‖ ^ 2) + ε) :
    (∫ z : Plane × Plane, a (z.1 - z.2) * H z
      ∂(volume.restrict U).prod (volume.restrict U)) ≤
      a₀ * volume.real U * (1 + ε * volume.real (Metric.ball (0 : Plane) R)) := by
  let G := fun v : Plane => Real.exp (-Real.pi * ‖v‖ ^ 2)
  have hmass : (∫ v, G v) = 1 := by
    simpa [G, Real.pi_ne_zero] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) Real.pi_pos)
  have hGi : Integrable G := by
    by_contra h
    rw [integral_undef h] at hmass
    exact zero_ne_one hmass
  let S := Metric.closedBall (0 : Plane) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let E := S.indicator (fun _ : Plane => ε)
  have hEi : Integrable E := (integrable_indicator_iff hS).2
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top))
  let M := fun v => G v + E v
  have hMi : Integrable M := hGi.add hEi
  have hM0 (v : Plane) : 0 ≤ M v := by
    apply add_nonneg (Real.exp_pos _).le
    exact Set.indicator_nonneg (fun _ _ => hε) v
  have hMint : (∫ v, M v) = 1 + ε * volume.real (Metric.ball (0 : Plane) R) := by
    rw [show (∫ v, M v) = _ from integral_add hGi hEi, hmass,
      show (∫ v, E v) = _ from integral_indicator hS, setIntegral_const,
      smul_eq_mul, mul_comm]
    rw [show volume.real S = _ from
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : Plane) R]
  let F := fun z : Plane × Plane => a (z.1 - z.2) * H z
  have hFi : Integrable F ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact
      (hbounded.isCompact_closure.prod hbounded.isCompact_closure)).mono_set
        (Set.prod_mono subset_closure subset_closure)
  change (∫ z, F z ∂_) ≤ _
  rw [integral_prod F hFi]
  let K := a₀ * (1 + ε * volume.real (Metric.ball (0 : Plane) R))
  calc
    _ ≤ ∫ _ : Plane in U, K := by
      apply integral_mono_ae hFi.integral_prod_left
        (integrableOn_const.2 (Or.inr hbounded.measure_lt_top))
      filter_upwards [ae_restrict_mem hU, hFi.prod_right_ae] with x hx hrow
      have hxi := hMi.comp_sub_left x
      calc
        _ ≤ ∫ y in U, a₀ * M (x - y) := by
          apply setIntegral_mono_on hrow (hxi.const_mul a₀).integrableOn hU
          intro y hy
          change a (x - y) * H (x, y) ≤ a₀ * M (x - y)
          by_cases h : ‖x - y‖ ≤ R
          · have hs : x - y ∈ S := by simpa [S, Metric.mem_closedBall, dist_zero_right] using h
            calc
              _ ≤ a₀ * H (x, y) := mul_le_mul_of_nonneg_right (hnear _ h) (hpos x hx y hy)
              _ ≤ a₀ * M (x - y) := by
                apply mul_le_mul_of_nonneg_left _ ha₀
                simpa [M, E, G, Set.indicator_of_mem hs] using hoverlap x hx y hy h
          · exact (mul_nonpos_of_nonpos_of_nonneg (hfar _ (lt_of_not_ge h))
                (hpos x hx y hy)).trans (mul_nonneg ha₀ (hM0 _))
        _ = a₀ * (∫ y in U, M (x - y)) := integral_const_mul _ _
        _ ≤ a₀ * (∫ y, M (x - y)) := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hxi (Filter.Eventually.of_forall fun y => hM0 (x-y))) ha₀
        _ = K := by rw [integral_sub_left_eq_self M volume x, hMint]
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; dsimp [K]; ring
end SedenionicHopf.Brody
