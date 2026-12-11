import SedenionicHopf.LaguerreBasis
import SedenionicHopf.GaussianFourierTest

/-!
# Parameter differentiation of the planar Gaussian spectrum

The Euler derivative of Lₘ supplies the step from m to m+1.
The parameter is complex and the frequency is fixed.
-/

namespace SedenionicHopf.LaguerreSlope

open Finset LaguerreParity

noncomputable section

private def term (m k : ℕ) (t : ℂ) :=
  (-1:ℂ)^k * (m.choose k : ℂ) * t^k / (k.factorial : ℂ)

private def J (m : ℕ) (t : ℂ) :=
  ∑ k ∈ range (m+1), (k : ℂ) * term m k t

private theorem step (m k : ℕ) (t : ℂ) :
    ((m:ℂ)+1) * term (m+1) (k+1) t =
      ((m:ℂ)+1 + (k+1:ℕ)) * term m (k+1) t - t * term m k t := by
  have h : ((m:ℂ)+1) * (m.choose k : ℂ) =
      ((m.choose k : ℂ) + m.choose (k+1)) * ((k:ℂ)+1) := by
    have h' := Nat.succ_mul_choose_eq m k
    rw [Nat.choose_succ_succ] at h'
    exact_mod_cast h'
  unfold term
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos k).ne'
  rw [Nat.choose_succ_succ',Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  field_simp
  linear_combination -((-1:ℂ)^k * t^k * t * ((k:ℂ)+1) * (k.factorial:ℂ)^2) * h

private theorem recurrence (m : ℕ) (t : ℂ) :
    ((m:ℂ)+1) * L (m+1) t = ((m:ℂ)+1 - t) * L m t + J m t := by
  have aux : (∑ k ∈ range (m+1), ((m:ℂ)+1 + k) * term m k t) =
      ((m:ℂ)+1) * L m t + J m t := by
    simp only [J,L,term,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_mul _ _ _
  let g := fun k => ((m:ℂ)+1 + k) * term m k t
  have he : (∑ k ∈ range (m+1+1), g k) = ((m:ℂ)+1) * L m t + J m t := by
    rw [sum_range_succ, ← aux]
    simp [g,term,Nat.choose_eq_zero_of_lt]
  change ((m:ℂ)+1) * (∑ k ∈ range (m+1+1), term (m+1) k t) = _
  rw [mul_sum,sum_range_succ']
  rw [sum_range_succ'] at he
  simp_rw [step]
  rw [sum_sub_distrib,← mul_sum]
  have hz : ((m:ℂ)+1) * term (m+1) 0 t = g 0 := by simp [g,term]
  rw [hz]
  change (∑ k ∈ range (m+1), g (k+1)) - t * L m t + g 0 = _
  linear_combination he

private theorem term_deriv (m k : ℕ) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    HasDerivAt (fun z : ℂ => term m k (c/z)) (-(k:ℂ) * term m k (c/b) / b) b := by
  have hd := (((((hasDerivAt_const b c).div (hasDerivAt_id' b) hb).pow k).const_mul
    ((-1:ℂ)^k * m.choose k)).div_const (k.factorial : ℂ))
  convert hd using 1
  unfold term
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ]
    field_simp
    ring

private theorem L_deriv (m : ℕ) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    HasDerivAt (fun z : ℂ => L m (c/z)) (-J m (c/b) / b) b := by
  convert HasDerivAt.sum (u := range (m+1)) (fun k _ => term_deriv m k hb c) using 1
  simp only [J,neg_mul,← sum_div,← sum_neg_distrib]

/-- The expected transform of the m-th squared-radius moment. -/
def image (m : ℕ) (b c : ℂ) : ℂ :=
  m.factorial * (Real.pi / b) / b^m * Complex.exp (-c/b) * L m (c/b)

/-- Raising the moment by differentiating the Gaussian parameter. -/
theorem derivative (m : ℕ) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    HasDerivAt (fun z : ℂ => image m z c) (-image (m+1) b c) b := by
  have hd := ((((hasDerivAt_const b (Real.pi:ℂ)).div (hasDerivAt_id' b) hb).const_mul
    (m.factorial : ℂ)).div ((hasDerivAt_id' b).pow m) (pow_ne_zero _ hb))
  have he := ((hasDerivAt_const b (-c)).div (hasDerivAt_id' b) hb).cexp
  have h := recurrence m (c/b)
  have hm : (m:ℂ) * b^(m-1) = m * b^m / b := by
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hb]
  have hd' : HasDerivAt (fun z : ℂ => (m.factorial : ℂ) * (Real.pi / z) / z^m)
      (-((m:ℂ)+1) * (m.factorial * (Real.pi / b) / b^m) / b) b := by
    convert hd using 1
    rw [hm]
    generalize hx : b^m = x
    have hx' : x ≠ 0 := hx ▸ pow_ne_zero _ hb
    field_simp
    ring
  convert (hd'.mul he).mul (L_deriv m hb c) using 1
  simp only [image,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ b m]
  generalize hx : b^m = x
  have hx' : x ≠ 0 := hx ▸ pow_ne_zero _ hb
  rw [show (J m (c / b)) = ((m:ℂ)+1) * L (m+1) (c/b) -
    ((m:ℂ)+1 - c/b) * L m (c/b) by linear_combination -h]
  field_simp
  ring_nf
  field_simp

end
end SedenionicHopf.LaguerreSlope
