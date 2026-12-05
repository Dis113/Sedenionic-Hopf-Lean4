import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The logarithmic consequences of the planar Brody bounds

For a sequence `D d` representing the deficit in target dimension `d - 1`,
the manuscript bounds it between constant multiples of
`d * exp (-B * d) / (log d)^(3/2)` and `d * exp (-B * d)`.
This file takes those analytic estimates as hypotheses. It proves explicit
two-sided logarithmic inequalities, obtains the polynomial correction of
exponent one, and deduces the leading exponential rate. Specializing
`B = π / √3` yields the planar conclusions of §20.1 and §20.10.
-/

open Filter
open scoped Topology Asymptotics

namespace SedenionicHopf.Brody

/-- The two estimates in the first-moment bound (20.5), in complex dimension one.
Both constants are independent of the number `d` of homogeneous coordinates. -/
structure PlanarBounds (D : ℕ → ℝ) (B c C : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  bounds : ∀ᶠ d : ℕ in atTop,
    c * (d : ℝ) * Real.exp (-B * d) / Real.log (d : ℝ) ^ (3 / 2 : ℝ) ≤ D d ∧
    D d ≤ C * (d : ℝ) * Real.exp (-B * d)

variable {D : ℕ → ℝ} {B c C : ℝ}

/-- Explicit version of the remainder in (20.36), before passing to asymptotics. -/
theorem log_bounds (H : PlanarBounds D B c C) :
    ∀ᶠ d : ℕ in atTop,
      Real.log c + Real.log (d : ℝ) - (3 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) ≤
        Real.log (D d) + B * d ∧
      Real.log (D d) + B * d ≤ Real.log C + Real.log (d : ℝ) := by
  filter_upwards [H.bounds, eventually_gt_atTop (1 : ℕ)] with d h hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hlog := Real.log_pos hd1
  have hp := Real.rpow_pos_of_pos hlog (3 / 2 : ℝ)
  have he := Real.exp_pos (-B * (d : ℝ))
  have hD : 0 < D d := lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos H.lower_pos hd0) he) hp) h.1
  have hlow := Real.log_le_log (div_pos (mul_pos (mul_pos H.lower_pos hd0) he) hp) h.1
  have hupp := Real.log_le_log hD h.2
  rw [Real.log_div (mul_ne_zero (mul_ne_zero H.lower_pos.ne' hd0.ne') he.ne') hp.ne',
      Real.log_mul (mul_ne_zero H.lower_pos.ne' hd0.ne') he.ne',
      Real.log_mul H.lower_pos.ne' hd0.ne', Real.log_exp, Real.log_rpow hlog] at hlow
  rw [Real.log_mul (mul_ne_zero H.upper_pos.ne' hd0.ne') he.ne',
      Real.log_mul H.upper_pos.ne' hd0.ne', Real.log_exp] at hupp
  constructor <;> linarith

/-- The remainder estimate in precisely the big-O form of (20.36). -/
theorem log_remainder (H : PlanarBounds D B c C) :
    (fun d : ℕ => -Real.log (D d) - (B * d - Real.log (d : ℝ))) =O[atTop]
      (fun d : ℕ => Real.log (Real.log (d : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (|Real.log c| + |Real.log C| + 3 / 2)
  have ht : Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [log_bounds H, ht.eventually (eventually_ge_atTop (1 : ℝ))] with d hd hlarge
  change 1 ≤ Real.log (Real.log (d : ℝ)) at hlarge
  have hnonneg : 0 ≤ Real.log (Real.log (d : ℝ)) := zero_le_one.trans hlarge
  change abs (-Real.log (D d) - (B * d - Real.log (d : ℝ))) ≤
    (|Real.log c| + |Real.log C| + 3 / 2) * |Real.log (Real.log (d : ℝ))|
  rw [abs_of_nonneg hnonneg]
  have hc := mul_le_mul_of_nonneg_left hlarge (abs_nonneg (Real.log c))
  have hC := mul_le_mul_of_nonneg_left hlarge (abs_nonneg (Real.log C))
  have hc0 := abs_nonneg (Real.log c)
  have hC0 := abs_nonneg (Real.log C)
  have hc1 := neg_le_abs (Real.log c)
  have hC1 := le_abs_self (Real.log C)
  obtain ⟨hl, hu⟩ := hd
  apply abs_le.mpr
  constructor <;> linarith

/-- The polynomial exponent in `D d = d^(1+o(1)) exp(-Bd)` is one. -/
theorem polynomial_exponent (H : PlanarBounds D B c C) :
    Tendsto (fun d : ℕ => (Real.log (D d) + B * d) / Real.log (d : ℝ))
      atTop (𝓝 1) := by
  have hlogTop : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto
      (fun d : ℕ => Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogTop
  have constSmall (a : ℝ) : Tendsto (fun d : ℕ => a / Real.log (d : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_const_log_atTop (c := a)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have coeff : Tendsto (fun _ : ℕ => (3 / 2 : ℝ)) atTop (𝓝 (3 / 2 : ℝ)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun d : ℕ => 1 + Real.log c / Real.log (d : ℝ) -
      (3 / 2 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)))
    (h := fun d : ℕ => 1 + Real.log C / Real.log (d : ℝ)) ?_ ?_ ?_ ?_
  · simpa only [add_zero, mul_zero, sub_zero] using
      (one.add (constSmall (Real.log c))).sub (coeff.mul small)
  · simpa only [add_zero] using one.add (constSmall (Real.log C))
  · filter_upwards [log_bounds H, eventually_gt_atTop (1 : ℕ)] with d h hd
    have hpos := Real.log_pos (show (1 : ℝ) < d by exact_mod_cast hd)
    apply (le_div_iff₀ hpos).2
    calc
      _ = Real.log c + Real.log (d : ℝ) -
          (3 / 2 : ℝ) * Real.log (Real.log (d : ℝ)) := by
            field_simp [hpos.ne']
            ring
      _ ≤ _ := h.1
  · filter_upwards [log_bounds H, eventually_gt_atTop (1 : ℕ)] with d h hd
    have hpos := Real.log_pos (show (1 : ℝ) < d by exact_mod_cast hd)
    apply (div_le_iff₀ hpos).2
    calc
      _ ≤ Real.log C + Real.log (d : ℝ) := h.2
      _ = _ := by
        field_simp [hpos.ne']
        ring

/-- The leading exponential rate in target dimension `d - 1`, the planar
conclusion of (20.2) after substituting the sharp exponent for `B`. -/
theorem exponential_rate (H : PlanarBounds D B c C) :
    Tendsto (fun d : ℕ => -Real.log (D d) / (d : ℝ)) atTop (𝓝 B) := by
  have small : Tendsto (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have constB : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
  have hlim : Tendsto (fun d : ℕ => B -
      ((Real.log (D d) + B * d) / Real.log (d : ℝ)) *
        (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 B) := by
    simpa only [mul_zero, sub_zero] using constB.sub ((polynomial_exponent H).mul small)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hlog := Real.log_pos hd1
  field_simp [hlog.ne', hd0.ne']

/-- The leading rate already follows from the weaker Fourier estimate (20.7)
and the periodic estimate (20.10), without using the thin-annulus estimate for
the polynomial correction. Here `D d` can in particular be `1 - ρ d`. -/
theorem rate_of_fourier_and_periodic {K : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ d : ℕ in atTop, 0 < D d)
    (hfourier : ∀ᶠ d : ℕ in atTop, -Real.log (D d) ≤
      B * d + K * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))
    (hperiodic : ∀ᶠ d : ℕ in atTop, D d ≤ C * (d : ℝ) * Real.exp (-B * d)) :
    Tendsto (fun d : ℕ => -Real.log (D d) / (d : ℝ)) atTop (𝓝 B) := by
  have hsmall : Tendsto (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun d : ℕ => Real.sqrt (Real.log (d : ℝ) / (d : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsmall
  have hs : Tendsto (fun d : ℕ => Real.log C / (d : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop (a := Real.log C) tendsto_const_nhds tendsto_natCast_atTop_atTop
  have bLim : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
  have kLim : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun d : ℕ => B - Real.log C / d - Real.log (d : ℝ) / d)
    (h := fun d : ℕ => B + K * Real.sqrt (Real.log (d : ℝ) / d)) ?_ ?_ ?_ ?_
  · simpa only [sub_zero] using (bLim.sub hs).sub hsmall
  · simpa only [mul_zero, add_zero] using bLim.add (kLim.mul hroot)
  · filter_upwards [hpos, hperiodic, eventually_gt_atTop (1 : ℕ)] with d hp he hd
    have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
    have hdp : (0 : ℝ) < d := lt_trans zero_lt_one hd1
    have hl := Real.log_le_log hp he
    rw [Real.log_mul (mul_ne_zero hC.ne' hdp.ne') (Real.exp_pos _).ne',
        Real.log_mul hC.ne' hdp.ne', Real.log_exp] at hl
    apply (le_div_iff₀ hdp).2
    calc
      _ = B * d - Real.log C - Real.log (d : ℝ) := by field_simp [hdp.ne']
      _ ≤ _ := by linarith
  · filter_upwards [hfourier, eventually_gt_atTop (1 : ℕ)] with d h hd
    have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
    have hdp : (0 : ℝ) < d := lt_trans zero_lt_one hd1
    have hrad : (d : ℝ) * Real.log d = (Real.log (d : ℝ) / d) * (d : ℝ)^2 := by
      field_simp [hdp.ne']
      ring
    rw [hrad, Real.sqrt_mul (div_nonneg (Real.log_pos hd1).le hdp.le),
        Real.sqrt_sq hdp.le] at h
    apply (div_le_iff₀ hdp).2
    linarith

/-- The density of a single admissible construction bounds the optimal density
from below. For a mean-one energy field its reciprocal peak is that density. -/
theorem periodic_bound_of_reciprocal_peak {ρ M : ℕ → ℝ}
    (hcandidate : ∀ᶠ d in atTop, 1 / M d ≤ ρ d)
    (hpeak : ∀ᶠ d : ℕ in atTop,
      1 ≤ M d ∧ M d ≤ 1 + C * (d : ℝ) * Real.exp (-B * d)) :
    ∀ᶠ d : ℕ in atTop, 1 - ρ d ≤ C * (d : ℝ) * Real.exp (-B * d) := by
  filter_upwards [hcandidate, hpeak] with d hc hp
  have hM : 0 < M d := zero_lt_one.trans_le hp.1
  calc
    1 - ρ d ≤ 1 - 1 / M d := sub_le_sub_left hc 1
    _ = (M d - 1) / M d := by field_simp [hM.ne']
    _ ≤ M d - 1 := div_le_self (sub_nonneg.mpr hp.1) hp.1
    _ ≤ _ := by linarith [hp.2]

/-- The Fourier obstruction and the peak estimate on an admissible periodic
family yield the leading rate for the optimal deficit. Taking `B = π / √3`
gives the planar sharp exponent in (20.2). -/
theorem rate_of_fourier_and_reciprocal_peak {ρ M : ℕ → ℝ} {K : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ d in atTop, 0 < 1 - ρ d)
    (hfourier : ∀ᶠ d : ℕ in atTop, -Real.log (1 - ρ d) ≤
      B * d + K * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))
    (hcandidate : ∀ᶠ d in atTop, 1 / M d ≤ ρ d)
    (hpeak : ∀ᶠ d : ℕ in atTop,
      1 ≤ M d ∧ M d ≤ 1 + C * (d : ℝ) * Real.exp (-B * d)) :
    Tendsto (fun d : ℕ => -Real.log (1 - ρ d) / (d : ℝ)) atTop (𝓝 B) :=
  rate_of_fourier_and_periodic (D := fun d => 1 - ρ d) hC hpos hfourier
    (periodic_bound_of_reciprocal_peak hcandidate hpeak)

end SedenionicHopf.Brody
