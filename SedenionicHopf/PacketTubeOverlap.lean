import SedenionicHopf.PacketTube
import SedenionicHopf.PacketTubeGeometry

/-!
# Shifted tube intersection for Lemma 20.16
-/

namespace SedenionicHopf.PacketTubeOverlap

open MeasureTheory Metric Filter EuclideanWirtinger Packet PacketTube PacketTubeLine
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R H r l : ℝ} {θ φ : Source 1}

/-- Cost in the widened-tube estimate, independent of angles and scales. -/
def cost : ℝ := 12^4 * 2 * mass

theorem cost_nonneg : 0 ≤ cost := mul_nonneg (by norm_num) mass_nonneg

private theorem crossing (hθ : ‖θ‖ = 1) (hs : ⟪φ,J θ⟫ ≠ 0) (Y : Source 1) :
    let K := fun x => decay ⟪Y-x,J φ⟫ * decay ⟪x,J θ⟫
    Integrable K ∧ (∫ x, K x) = |⟪φ,J θ⟫|⁻¹ * mass := by
  intro K
  let b (v : ℝ) := ⟪Y,J φ⟫ - v * ⟪J θ,J φ⟫
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have hemb : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hsk : ⟪θ,J φ⟫ = -⟪φ,J θ⟫ := by
    rw [J,ComplexStructure.inner_J_right,real_inner_comm φ _]
  have ho : ⟪θ,J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
  have hu : ⟪J θ,J θ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,J,ComplexStructure.norm_J,hθ,one_pow]
  have hK : K ∘ A = fun z => decay (⟪φ,J θ⟫*z.1 + b z.2) * decay (1*z.2) := by
    funext z
    simp only [K, Function.comp_apply, ha, inner_sub_left, inner_add_left, real_inner_smul_left,
      hsk, ho, hu, mul_zero, zero_add, mul_one, one_mul]
    unfold b
    ring_nf
  obtain ⟨hi,he⟩ := shear hs one_ne_zero b (by unfold b; fun_prop)
  rw [← hm.integral_comp hemb, ← hm.integrable_comp_emb hemb]
  change Integrable (K ∘ A) ∧ (∫ x, (K ∘ A) x) = |⟪φ,J θ⟫|⁻¹ * mass
  rw [hK]
  exact ⟨hi,by simpa only [abs_one, inv_one, mul_one, mass] using he⟩

private theorem transverse (hR : 1 ≤ R) (φ x : Source 1) :
    (weight R 1 φ x ^ 4)⁻¹ ≤ decay ⟪x,J φ⟫ := by
  have hr := zero_lt_one.trans_le hR
  have h := one_le hR le_rfl φ x
  have hp := zero_lt_one.trans_le h
  have ht : 1 + |⟪x,J φ⟫| ≤ weight R 1 φ x := by
    rw [weight, div_one]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  unfold decay
  refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans (pow_le_pow_right₀ h (by decide))

/-- For almost parallel directions we retain a whole tube. Otherwise
the two normal coordinates give a chart with Jacobian the absolute sine. -/
private theorem envelope (hR : 1 ≤ R) (hH : 1 ≤ H) (hθ : ‖θ‖ = 1)
    (ha : H ≤ 1+R*|⟪φ,J θ⟫|) (Y : Source 1) :
    ∃ K : Source 1 → ℝ, Integrable K ∧ (∫ x, K x) ≤ (2*R/H)*mass ∧
      ∀ x, (weight R 1 θ x ^ 4)⁻¹ * (weight R 1 φ (Y-x) ^ 4)⁻¹ ≤ K x := by
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  by_cases hs : H ≤ 2
  · obtain ⟨hi,he⟩ := major_bound hR le_rfl hθ
    refine ⟨fun x => R*major R 1 θ x, hi.const_mul _, ?_, ?_⟩
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left he hr.le).trans (mul_le_mul_of_nonneg_right ?_ mass_nonneg)
      rw [le_div_iff₀ hh, mul_comm R H]
      exact mul_le_mul_of_nonneg_right hs hr.le
    · intro x
      change _ ≤ R * major R 1 θ x
      rw [major, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      refine mul_le_of_le_one_right (by positivity) ?_
      have hw := one_le hR le_rfl φ (Y-x)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hw)
  · have hsin : 0 < |⟪φ,J θ⟫| := by
      have hprod : 0 < R*|⟪φ,J θ⟫| := by linarith
      exact pos_of_mul_pos_right hprod hr.le
    obtain ⟨hi,he⟩ := crossing hθ (abs_pos.mp hsin) Y
    refine ⟨_,hi,he.trans_le (mul_le_mul_of_nonneg_right ?_ mass_nonneg),?_⟩
    · rw [← one_div, div_le_div_iff₀ hsin hh]
      linarith
    · intro x
      rw [mul_comm]
      exact mul_le_mul (transverse hR φ _) (transverse hR θ _) (by positivity) (nonneg _)

private theorem separate {a b w : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : 1 ≤ w) (h : w ≤ 12*a*b) (hr : 0 < R) :
    R⁻¹*(a^12)⁻¹ * (R⁻¹*(b^12)⁻¹) ≤
      (12^4*(w^4)⁻¹*(R^2)⁻¹) * ((a^4)⁻¹ * (b^4)⁻¹) := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hw' := zero_lt_one.trans_le hw
  have h₁ : w ≤ 12*a^2*b^2 := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_self_pow₀ ha (by decide : 2 ≠ 0)) (by norm_num))
    (le_self_pow₀ hb (by decide : 2 ≠ 0)) hb'.le (by positivity))
  have h₂ := pow_le_pow_left₀ hw'.le h₁ 4
  have h₃ : (a^8*b^8)⁻¹ ≤ 12^4*(w^4)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₂]
  calc
    _ = ((a^8*b^8)⁻¹ * (R^2)⁻¹) * ((a^4)⁻¹ * (b^4)⁻¹) := by
      simp only [mul_inv, ← inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃
      (by positivity)) (by positivity)

/-- The anisotropic tube intersection estimate (intersect34), including
both direction-dependent shifts inside the convolution. -/
theorem intersect34 (hR : 1 ≤ R) (hH : 1 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (ha : H ≤ 1+R*|⟪φ,J θ⟫|) (hb : 1+R*|⟪φ,J θ⟫| ≤ 2*H) (y : Source 1) :
    (∫ x, tube R θ x * tube R φ (y + shift r l θ - shift r l φ - x)) ≤ cost * major R H θ y := by
  let Y := y + shift r l θ - shift r l φ
  let W := weight R H θ y
  let D := 12^4*(W^4)⁻¹*(R^2)⁻¹
  have hRp := zero_lt_one.trans_le hR
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨K,hi,he,hk⟩ := envelope hR hH hθ ha Y
  refine le_trans (b := ∫ x, D*K x) ?_ ?_
  · refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hi.const_mul D)
      (Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (tube_nonneg hR _ _) (tube_nonneg hR _ _)
    · exact (separate (one_le hR le_rfl θ x) (one_le hR le_rfl φ (Y-x)) (one_le hR hH θ y)
        (PacketTubeGeometry.compare hR hH hr hr' hl hθ hφ hclose hb y x) hRp).trans
          (mul_le_mul_of_nonneg_left (hk x) hD)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hD).trans_eq ?_
    have hcancel : (R^2)⁻¹ * R = R⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hRp.ne', mul_one]
    calc
      _ = cost * (((R^2)⁻¹ * R) * H⁻¹ * (W^4)⁻¹) := by unfold D cost; ring
      _ = _ := by unfold W; rw [hcancel, major, mul_inv]

end
end SedenionicHopf.PacketTubeOverlap
