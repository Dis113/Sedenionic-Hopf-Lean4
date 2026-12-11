import SedenionicHopf.PacketTubeOverlap

/-!
# A single majorant for all shifted overlaps in a sector
-/

namespace SedenionicHopf.PacketDyadic

open MeasureTheory Metric Filter EuclideanWirtinger Packet PacketTube PacketTubeOverlap
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The factor in front of the logarithm in the integral bound. -/
def C : ℝ := 2 / Real.log 2 * (cost * mass)

theorem C_nonneg : 0 ≤ C := mul_nonneg
  (div_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  (mul_nonneg cost_nonneg mass_nonneg)

private theorem scales {R : ℝ} (hR : 1 ≤ R) :
    ∃ S : Finset ℕ, (S.card : ℝ) ≤ 2 / Real.log 2 * Real.log (2*R) ∧
      ∀ t : ℝ, 1 ≤ t → t ≤ 2*R → ∃ k ∈ S, (2:ℝ)^k ≤ t ∧ t ≤ 2*2^k := by
  have h : (1:ℝ) < 2 := by norm_num
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (show 1 ≤ 2*R by linarith) h
  refine ⟨Finset.range (n+1), ?_, ?_⟩
  · have h₁ := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at h₁
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2*R by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos h), Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    linarith only [h₁,h₂]
  · intro t ht ht'
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ht h
    refine ⟨k, Finset.mem_range.mpr ?_, hk, ?_⟩
    · by_contra hle
      exact (not_le_of_gt hu) ((pow_le_pow_right₀ h.le (le_of_not_gt hle)).trans (hk.trans ht'))
    · rw [pow_succ, mul_comm] at hk'
      exact hk'.le

/-- A continuous, nonnegative envelope independent of the second direction
and the shift parameters. One widened tube per dyadic scale suffices. -/
theorem bound {R : ℝ} {θ : Source 1} (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) :
    ∃ E : Source 1 → ℝ, Continuous E ∧ Integrable E ∧ (∀ y, 0 ≤ E y) ∧
      (∫ y, E y) ≤ C * Real.log (2*R) ∧
      ∀ {r l : ℝ} {φ : Source 1}, 0 ≤ r → r ≤ 2*R → 1 ≤ l → ‖φ‖ = 1 → ‖θ-φ‖ ≤ 1 →
      ∀ y, (∫ x, tube R θ x * tube R φ (y + shift r l θ - shift r l φ - x)) ≤ E y := by
  obtain ⟨S,hS,hcover⟩ := scales hR
  let F (k : ℕ) (y : Source 1) := cost * major R (2^k) θ y
  have hh (k : ℕ) : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hF (k : ℕ) (y : Source 1) : 0 ≤ F k y :=
    mul_nonneg cost_nonneg (major_nonneg hR (hh k) θ y)
  have hi (k : ℕ) : Integrable (F k) :=
    (major_bound hR (hh k) hθ).1.const_mul _
  refine ⟨fun y => ∑ k ∈ S, F k y, continuous_finset_sum _ fun k _ =>
    continuous_const.mul (continuous_major hR (hh k) θ),
    integrable_finset_sum _ (fun k _ => hi k), fun y =>
    Finset.sum_nonneg fun k _ => hF k y, ?_, ?_⟩
  · rw [integral_finset_sum S fun k _ => hi k]
    calc
      _ ≤ ∑ _k ∈ S, cost * mass := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold F
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (major_bound hR (hh k) hθ).2 cost_nonneg
      _ = S.card * (cost * mass) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hS (mul_nonneg cost_nonneg mass_nonneg)).trans_eq
        (by unfold C; ring)
  · intro r l φ hr hr' hl hφ hclose y
    have hRp := zero_lt_one.trans_le hR
    have ht : 1 + R*|⟪φ,J θ⟫| ≤ 2*R := by
      have hx : |⟪φ,J θ⟫| ≤ 1 := by
        simpa only [hφ, J, ComplexStructure.norm_J, hθ, mul_one] using abs_real_inner_le_norm φ (J θ)
      linarith [mul_le_of_le_one_right hRp.le hx]
    obtain ⟨k,hk,ha,hb⟩ := hcover (1+R*|⟪φ,J θ⟫|) (le_add_of_nonneg_right (by positivity)) ht
    refine (intersect34 hR (hh k) hr hr' hl hθ hφ hclose ha hb y).trans ?_
    exact Finset.single_le_sum (f := fun j => F j y) (fun j _ => hF j y) hk

end
end SedenionicHopf.PacketDyadic
