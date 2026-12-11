import SedenionicHopf.Chapter20Directional

/-!
# Direct pairing for the middle moments of Corollary 20.20

After normalizing f, split the product into powers of |f|^p, |g|²
and |g|⁴/L. Their exponents are nonnegative and sum to one. Bounding
each factor by the corresponding power of the sum gives the required
interpolation and Hölder estimate uniformly, including both endpoints.
-/

namespace SedenionicHopf.MomentMiddle

open MeasureTheory Filter EuclideanWirtinger Chapter20Directional
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem product {L p x y : ℝ} (hL : 0 < L) (hp : 4/3 ≤ p) (hp' : p ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ L^(1/p-1/2) * (x^p + y^2 + y^4/L) := by
  let u := 1/p
  let v := 3/2 - 2/p
  let w := 1/p - 1/2
  let T := x^p + y^2 + y^4/L
  have hp0 : 0 < p := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : 0 ≤ w := sub_nonneg.mpr ((le_div_iff₀ hp0).mpr (by linarith))
  have ht : 0 ≤ T := by unfold T; positivity
  have h₁ : x^p ≤ T := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have h₂ : y^2 ≤ T := le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h₄ : y^4 ≤ T * L := (div_le_iff₀ hL).mp (le_add_of_nonneg_left (by positivity))
  have he : (↑(2 : ℕ) : ℝ)*v + ↑(4 : ℕ)*w = 1 := by unfold v w; push_cast; ring
  calc
    x*y = (x^p)^u * ((y^2)^v * (y^4)^w) := by
      rw [← Real.rpow_mul hx, ← Real.rpow_natCast_mul hy, ← Real.rpow_natCast_mul hy,
        ← Real.rpow_add' hy (ne_of_eq_of_ne he one_ne_zero),
        show p*u = 1 by unfold u; field_simp,
        he,
        Real.rpow_one, Real.rpow_one]
    _ ≤ T^u * (T^v * (T*L)^w) := by
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ hu)
        (mul_le_mul (Real.rpow_le_rpow (by positivity) h₂ hv)
          (Real.rpow_le_rpow (by positivity) h₄ hw) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = L^w * T := by
      rw [Real.mul_rpow ht hL.le, ← mul_assoc (T^v), ← mul_assoc,
        ← Real.rpow_add_of_nonneg ht hv hw, ← Real.rpow_add_of_nonneg ht hu (add_nonneg hv hw),
        show u + (v+w) = 1 by unfold u v w; ring, Real.rpow_one, mul_comm]

/-- The power of L is zero at p = 2 and one quarter at p = 4/3. -/
theorem pair {D V L p : ℝ} {f : L²} {g : E → ℂ}
    (hV : 0 < V) (hL : 0 < L) (hp : 4/3 ≤ p) (hp' : p ≤ 2)
    (hf : Integrable (fun x => ‖f x‖^p))
    (h2 : Integrable (fun x => ‖g x‖^2)) (h4 : Integrable (fun x => ‖g x‖^4))
    (h2' : (∫ x, ‖g x‖^2) ≤ D*V) (h4' : (∫ x, ‖g x‖^4) ≤ D*V*L) :
    ‖∫ x, f x * conj (g x)‖ / V ≤ (1 + 2*D) * L^(1/p-1/2) * eta V p f := by
  have hp0 : 0 < p := by linarith
  have hY : 0 ≤ ∫ x, ‖f x‖^p := integral_nonneg fun _ => by positivity
  rcases hY.eq_or_lt with h | h
  · have hzero : (fun x => f x * conj (g x)) =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => by positivity) hf).mp
        h.symm] with x hx
      change ‖f x‖^p = 0 at hx
      have he := (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _) |>.mp hx).1
      simp [norm_eq_zero.mp he]
    rw [integral_congr_ae hzero, eta, ← h, Real.zero_rpow (by positivity)]
    simp
  let e := eta V p f
  have he : 0 < e := by unfold e eta; positivity
  have hn : (∫ x, ‖f x‖^p) / e^p = V := by
    rw [OuterTree.normalize_eta h.le hV he hp0]
    change V * (e/e)^p = V
    rw [div_self he.ne', Real.one_rpow, mul_one]
  let T (x : E) := ‖f x‖^p / e^p + ‖g x‖^2 + ‖g x‖^4 / L
  have hsum : Integrable (fun x => ‖f x‖^p / e^p + ‖g x‖^2) := (hf.div_const _).add h2
  have hi : Integrable T := hsum.add (h4.div_const _)
  have ht : (∫ x, T x) ≤ (1 + 2*D)*V := by
    unfold T
    rw [integral_add hsum (h4.div_const _),
      integral_add (hf.div_const _) h2, integral_div, integral_div, hn]
    exact (add_le_add (add_le_add le_rfl h2') ((div_le_iff₀ hL).mpr h4')).trans_eq (by ring)
  rw [div_le_iff₀ hV]
  refine (norm_integral_le_of_norm_le (hi.const_mul (e * L^(1/p-1/2))) ?_).trans ?_
  · filter_upwards with x
    rw [norm_mul, RCLike.norm_conj]
    have hxy := product hL hp hp' (div_nonneg (norm_nonneg (f x)) he.le) (norm_nonneg (g x))
    rw [Real.div_rpow (norm_nonneg _) he.le] at hxy
    unfold T
    rw [mul_assoc e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hxy he.le)
    field_simp
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold e; ring)

end
end SedenionicHopf.MomentMiddle
