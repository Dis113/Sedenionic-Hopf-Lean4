import SedenionicHopf.SphereScale

/-!
# Optimal threshold on a single spherical band

With t³ = M ε the choice A = 1/t turns both terms into constants
times V t. At t = 0 the threshold 1 works without dividing by t.
-/

namespace SedenionicHopf.SphereBalance

noncomputable section

theorem choose {X : ℝ} (hx : 0 ≤ X) :
    ∃ A : ℝ, 0 < A ∧ Real.sqrt (X * A) = X ^ (1/3:ℝ) ∧
      Real.sqrt (X / A) = (X ^ (1/3:ℝ))^2 := by
  rcases hx.eq_or_lt with h|h
  · subst X
    exact ⟨1,zero_lt_one,by simp [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)],
      by simp [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)]⟩
  let t := X ^ (1/3:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos h _
  have he : t^3 = X := by
    unfold t
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  refine ⟨t⁻¹, by positivity, ?_, ?_⟩
  · rw [show X * t⁻¹ = t^2 by rw [← he]; field_simp; ring, Real.sqrt_sq ht.le]
  · rw [show X / t⁻¹ = (t^2)^2 by rw [← he,div_inv_eq_mul]; ring,
      Real.sqrt_sq (sq_nonneg _)]

/-- The square root of the product of the energy bounds contributes
exactly one power of V, including when the test vanishes. -/
theorem optimize {M ε V D L T W : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hV : 0 < V) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (h : ∀ A : ℝ, 0 < A →
      W ≤ T * V * Real.sqrt (M * A * ε) +
        2 * (Real.sqrt (D*V) * Real.sqrt (L * V * Real.sqrt (M * ε / A)))) :
    W / V ≤ (T + 2 * (Real.sqrt D * Real.sqrt L)) * (M * ε) ^ (1/3:ℝ) := by
  obtain ⟨A,hA,h1,h2⟩ := choose (mul_nonneg hM hε)
  refine (div_le_iff₀ hV).mpr ((h A hA).trans_eq ?_)
  rw [mul_right_comm M A ε,h1,h2,Real.sqrt_mul hD,Real.sqrt_mul (mul_nonneg hL hV.le),
    Real.sqrt_mul hL,Real.sqrt_sq (by positivity)]
  linear_combination 2 * Real.sqrt D * Real.sqrt L * (M * ε) ^ (1/3:ℝ) *
    (Real.sq_sqrt hV.le)

end
end SedenionicHopf.SphereBalance
