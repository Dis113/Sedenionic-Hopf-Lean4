import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Pointwise slope multiplier on the shell

At offset 1/π, the leading profile u exp(1−πu) is at most 1/π.
A one-sided quadratic remainder in the relative distance to the sign
change suffices for the shell upper estimate in Theorem 20.11.
-/

namespace SedenionicHopf.SlopeMultiplier

open Filter
open scoped Real

noncomputable section

variable {A K μ κ R s Q u x : ℝ}

/-- Sharp maximum of the leading profile. -/
theorem profile (u : ℝ) : u * Real.exp (1 - π * u) ≤ 1 / π := by
  rw [le_div_iff₀ Real.pi_pos, mul_right_comm]
  calc
    _ ≤ Real.exp (π * u - 1) * Real.exp (1 - π * u) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (π * u - 1)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, show π * u - 1 + (1 - π * u) = 0 by ring, Real.exp_zero]

private theorem quadratic_profile (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (1 - π * u) ≤ 2 * Real.exp 1 / π ^ 2 := by
  have h : (π * u) ^ 2 ≤ 2 * Real.exp (π * u) := by
    have hh := Real.pow_div_factorial_le_exp (π * u) (mul_nonneg Real.pi_pos.le hu) 2
    norm_num [Nat.factorial] at hh
    linarith
  rw [le_div_iff₀ (by positivity : 0 < π ^ 2)]
  calc
    _ = (π * u) ^ 2 * Real.exp (1 - π * u) := by ring
    _ ≤ 2 * Real.exp (π * u) * Real.exp (1 - π * u) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_sub_cancel]

private theorem denominator (hA : 0 ≤ A) (hK : 0 ≤ K) (hx : x ∈ Set.Icc (0 : ℝ) (1/2)) :
    A * x + K * x ^ 2 ≤ (A * x + (8 * A + 4 * K) * x ^ 2) * (1 - x) ^ 2 := by
  have h0 := hx.1
  have h1 := hx.2
  have h : 1 ≤ 4 * (1 - x) ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (2 * A + K) * x ^ 2 by positivity)
  linarith only [h2, show 0 ≤ A * x ^ 3 by positivity]

private def error (A K : ℝ) := (8 * A + 4 * K) * (2 * Real.exp 1 / π ^ 2)

private theorem polynomial (hA : 0 ≤ A) (hK : 0 ≤ K) (hR : 0 < R) (hu : 0 ≤ u) :
    (A * (u / R ^ 2) + (8 * A + 4 * K) * (u / R ^ 2) ^ 2) * Real.exp (1 - π * u) ≤
      (A * (u * Real.exp (1 - π * u)) + error A K / R ^ 2) / R ^ 2 := by
  calc
    _ = A / R ^ 2 * (u * Real.exp (1 - π * u)) +
        (8 * A + 4 * K) / R ^ 4 * (u ^ 2 * Real.exp (1 - π * u)) := by
      field_simp; ring
    _ ≤ A / R ^ 2 * (u * Real.exp (1 - π * u)) + (8 * A + 4 * K) / R ^ 4 * (2 * Real.exp 1 / π ^ 2) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (quadratic_profile hu) (by positivity))
    _ = _ := by unfold error; field_simp; ring

private theorem core {r : ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (htay : ∀ x ∈ Set.Icc (0 : ℝ) (1/2), max (r (Real.sqrt (1-x))) 0 ≤ A*x + K*x^2)
    (hR : 0 < R) (hs : R ^ 2 / 2 ≤ s) (hs' : s ≤ R ^ 2) :
    max (r (Real.sqrt s / R)) 0 * Real.exp (1 - π * (R ^ 2 - s)) ≤
      (A * ((R ^ 2 - s) * Real.exp (1 - π * (R ^ 2 - s))) + error A K / R ^ 2) / R ^ 6 * s ^ 2 := by
  let u := R ^ 2 - s
  have hu : 0 ≤ u := sub_nonneg.mpr hs'
  have hx : u / R ^ 2 ∈ Set.Icc (0 : ℝ) (1/2) := by
    refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < R ^ 2)).mpr ?_⟩
    unfold u
    linarith
  have h1 : 1 - u / R ^ 2 = s / R ^ 2 := by unfold u; field_simp
  have h2 := (htay _ hx).trans (denominator hA hK hx)
  rw [h1, Real.sqrt_div (by linarith [sq_nonneg R] : 0 ≤ s), Real.sqrt_sq hR.le] at h2
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 - π * u)).le).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (polynomial hA hK hR hu) (sq_nonneg _)).trans_eq ?_
  unfold u
  field_simp
  first | ring1 | left; ring

private def tilt (μ κ : ℝ) := π * (μ + 1 / π) / κ ^ 2

private theorem perturbation (hμ : 0 < μ) (hκ : 0 < κ) (hQ : 1 ≤ Q)
    (hQ' : tilt μ κ ≤ Q) (hs : 0 ≤ s) (hs' : s ≤ μ * Q + 1/π) :
    Real.exp (π * (κ ^ 2 * Q ^ 3)⁻¹ * s) ≤ 1 + 2 * tilt μ κ / Q := by
  have hp := zero_lt_one.trans_le hQ
  have h1 : s ≤ (μ + 1/π) * Q ^ 2 := by
    rw [add_mul]
    exact hs'.trans (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) hμ.le)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ)))
  let y := π * (κ ^ 2 * Q ^ 3)⁻¹ * s
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : y ≤ tilt μ κ / Q := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π * (κ ^ 2 * Q ^ 3)⁻¹)).trans_eq ?_
    unfold tilt
    field_simp
    ring
  have h2 := hx.trans ((div_le_one hp).mpr hQ')
  have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))).2
  rw [mul_div_assoc]
  change Real.exp y ≤ _
  linarith only [hx,h3,mul_le_of_le_one_right hy h2]

private theorem coefficient {D H P : ℝ} (hP : P ≤ A / π) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hμ : 0 < μ) (hQ : 1 ≤ Q) (hR : R ^ 2 = μ * Q + 1 / π) :
    (P + D / R ^ 2) * (1 + 2 * H / Q) ≤
      P + (D / μ + (A / π + D / μ) * (2 * H)) / Q := by
  have hp := zero_lt_one.trans_le hQ
  have h1 : D / R ^ 2 ≤ D / μ / Q := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hD (by positivity)
    rw [hR]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : D / R ^ 2 ≤ D / μ := h1.trans (div_le_self (by positivity) hQ)
  rw [mul_add, mul_one, add_div, ← add_assoc, mul_div_assoc (A / π + D / μ) (2 * H) Q]
  exact add_le_add (add_le_add (le_refl _) h1)
    (mul_le_mul_of_nonneg_right (add_le_add hP h2) (by positivity))

/-- The leading profile is attained at the offset used in the proof. -/
theorem profile_at_offset : (1 / π) * Real.exp (1 - π * (1 / π)) = 1 / π := by
  rw [mul_one_div_cancel (Real.pi_ne_zero), sub_self, Real.exp_zero, mul_one]

/-- Keep the full leading profile on the shell to quantify the
loss away from its maximum in Corollary 20.12. -/
theorem upper_profile {r : ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hμ : 0 < μ) (hκ : 0 < κ)
    (htay : ∀ x ∈ Set.Icc (0 : ℝ) (1/2), max (r (Real.sqrt (1-x))) 0 ≤ A*x + K*x^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q : ℝ in atTop, ∀ R s : ℝ,
      0 < R → R ^ 2 = μ * Q + 1/π → R ^ 2 / 2 ≤ s → s ≤ R ^ 2 →
      let lam := 1 + (κ ^ 2 * Q ^ 3)⁻¹
      max (r (Real.sqrt s / R)) 0 * Real.exp (π * lam * s) ≤
        (Real.exp (π * μ * Q) / R ^ 6 *
          (A * ((R ^ 2 - s) * Real.exp (1 - π * (R ^ 2 - s))) + C / Q)) *
            (lam ^ 4 * s ^ 2) := by
  let D := error A K
  let H := tilt μ κ
  let C := D / μ + (A / π + D / μ) * (2 * H)
  have hD : 0 ≤ D := by unfold D error; positivity
  have hH : 0 ≤ H := by unfold H tilt; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop H] with Q hQ hQ'
  intro R s hR hR' hs hs' lam
  have hq := zero_lt_one.trans_le hQ
  have h0 : 0 ≤ s := (by positivity : 0 ≤ R ^ 2 / 2).trans hs
  have hpert := perturbation hμ hκ hQ hQ' h0 (hs'.trans_eq hR')
  let u := R ^ 2 - s
  let P := A * (u * Real.exp (1 - π * u))
  have hu : 0 ≤ u := sub_nonneg.mpr hs'
  have hP : 0 ≤ P := by unfold P; positivity
  have hP' : P ≤ A / π :=
    (mul_le_mul_of_nonneg_left (profile u) hA).trans_eq (by ring)
  have hco := coefficient hP' hD hH hμ hQ hR'
  have hmain := core hA hK htay hR hs hs'
  have h1 : 1 ≤ lam := le_add_of_nonneg_right (by positivity)
  have hid : π * lam * s = (1 - π * (R ^ 2 - s)) +
      π * (κ ^ 2 * Q ^ 3)⁻¹ * s + π * μ * Q := by
    unfold lam
    rw [hR']
    field_simp
    ring
  rw [hid, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc]
  calc
    _ ≤ ((P + D / R ^ 2) / R ^ 6 * s ^ 2) * (1 + 2 * H / Q) * Real.exp (π * μ * Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hmain hpert (Real.exp_pos _).le
        (by change 0 ≤ ((P + D / R ^ 2) / R ^ 6 * s ^ 2); positivity)) (Real.exp_pos _).le
    _ = Real.exp (π * μ * Q) / R ^ 6 *
        ((P + D / R ^ 2) * (1 + 2 * H / Q)) * s ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hco (by positivity))
      (le_mul_of_one_le_left (sq_nonneg s) (one_le_pow₀ h1)) (sq_nonneg _)
      (by change 0 ≤ Real.exp (π * μ * Q) / R ^ 6 * (P + C / Q); positivity)

/-- Uniform pointwise upper estimate at offset 1/π. The Taylor
coefficient A corresponds to −a'(1)/2. -/
theorem upper {r : ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hμ : 0 < μ) (hκ : 0 < κ)
    (htay : ∀ x ∈ Set.Icc (0 : ℝ) (1/2), max (r (Real.sqrt (1-x))) 0 ≤ A*x + K*x^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q : ℝ in atTop, ∀ R s : ℝ,
      0 < R → R ^ 2 = μ * Q + 1/π → R ^ 2 / 2 ≤ s → s ≤ R ^ 2 →
      let lam := 1 + (κ ^ 2 * Q ^ 3)⁻¹
      max (r (Real.sqrt s / R)) 0 * Real.exp (π * lam * s) ≤
        (Real.exp (π * μ * Q) / R ^ 6 * (A / π + C / Q)) * (lam ^ 4 * s ^ 2) := by
  obtain ⟨C,hC,hbound⟩ := upper_profile hA hK hμ hκ htay
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with Q h
  intro R s hR hR' hs hs' lam
  refine (h R s hR hR' hs hs').trans ?_
  have hP := mul_le_mul_of_nonneg_left (profile (R ^ 2 - s)) hA
  rw [← mul_div_assoc, mul_one] at hP
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hP le_rfl)
    (by positivity)) (by positivity)

end
end SedenionicHopf.SlopeMultiplier
