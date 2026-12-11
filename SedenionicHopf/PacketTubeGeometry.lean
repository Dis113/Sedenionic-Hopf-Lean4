import SedenionicHopf.PacketChart

/-!
# Shifted geometry of two tubes in one angular sector
-/

namespace SedenionicHopf.PacketTubeGeometry

open MeasureTheory Metric Filter EuclideanWirtinger Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {R H r l : ℝ} {θ φ : Source 1}

private theorem unit_inner {u v : Source 1} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u,v⟫| ≤ 1 := by
  simpa [hu,hv] using abs_real_inner_le_norm u v

/-- Within one sector the normal displacement of the offset is controlled
by the sine of the angle between the two unit directions. -/
private theorem sector (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1) :
    |1 - ⟪φ,θ⟫| ≤ |⟪φ,J θ⟫| := by
  have hc : 0 ≤ ⟪φ,θ⟫ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hclose 2
    rw [norm_sub_sq_real, hθ, hφ, real_inner_comm φ θ] at h
    linarith
  have he := PacketChart.sq θ hθ φ
  rw [hφ] at he
  have hd := (le_abs_self _).trans (unit_inner hφ hθ)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq_abs]
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hd)]

private theorem offset (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (hb : 1+R*|⟪φ,J θ⟫| ≤ 2*H) :
    let d := shift r l θ - shift r l φ
    |⟪d,θ⟫| ≤ R ∧ |⟪d,J θ⟫| ≤ 2*H := by
  intro d
  have hd : d = ((1/2:ℝ) * -(r/l)) • J (θ-φ) := by
    simp only [d, shift, center, map_sub, smul_sub, smul_smul]
  have hp := zero_lt_one.trans_le hl
  have hs : |(1/2:ℝ) * -(r/l)| ≤ R := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_of_nonneg (div_nonneg hr hp.le)]
    linarith [div_le_self hr hl]
  constructor
  · refine (abs_real_inner_le_norm d θ).trans ?_
    rw [hd, norm_smul, Real.norm_eq_abs, J, ComplexStructure.norm_J, hθ, mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) hclose).trans hs
  · rw [hd, real_inner_smul_left, abs_mul, J, ComplexStructure.inner_J_J,
      inner_sub_left, real_inner_self_eq_norm_sq, hθ, one_pow]
    exact (mul_le_mul hs (sector hθ hφ hclose) (abs_nonneg _) ((abs_nonneg _).trans hs)).trans
      (by linarith)

private theorem components (hR : 1 ≤ R) (θ x : Source 1) :
    let A := weight R 1 θ x
    1 ≤ A ∧ |⟪x,θ⟫| ≤ R*A ∧ |⟪x,J θ⟫| ≤ A := by
  have h := zero_lt_one.trans_le hR
  have ht : 0 ≤ |⟪x,θ⟫|/R := by positivity
  simp only [weight, div_one]
  refine ⟨by linarith [abs_nonneg ⟪x,J θ⟫], ?_, by linarith⟩
  rw [mul_comm, ← div_le_iff₀ h]
  linarith [abs_nonneg ⟪x,J θ⟫]

private theorem rotate (hR : 1 ≤ R) (hφ : ‖φ‖ = 1) (z u : Source 1) (hu : ‖u‖ = 1) :
    |⟪z,u⟫| ≤ (R*|⟪φ,u⟫|+1)*weight R 1 φ z := by
  obtain ⟨h,h₁,h₂⟩ := components hR φ z
  have hv : ‖J φ‖ = 1 := by rw [J, ComplexStructure.norm_J, hφ]
  conv_lhs => rw [← PacketChart.expand φ hφ z, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul h₂ (unit_inner hv hu) (abs_nonneg _) (zero_le_one.trans h))).trans_eq ?_
  ring

private theorem triangle (x z d u : Source 1) :
    |⟪x+z-d,u⟫| ≤ |⟪x,u⟫| + |⟪z,u⟫| + |⟪d,u⟫| := by
  rw [sub_eq_add_neg,inner_add_left,inner_add_left,inner_neg_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (abs_add_le _ _) le_rfl

/-- Insert the two half-center shifts before testing the wider tube. -/
theorem compare (hR : 1 ≤ R) (hH : 1 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (hb : 1+R*|⟪φ,J θ⟫| ≤ 2*H) (y x : Source 1) :
    weight R H θ y ≤ 12 * weight R 1 θ x * weight R 1 φ (y+shift r l θ-shift r l φ-x) := by
  let d := shift r l θ - shift r l φ
  let z := y + shift r l θ - shift r l φ - x
  let A := weight R 1 θ x
  let B := weight R 1 φ z
  have hy : y = x+z-d := by unfold z d; abel
  have hRp := zero_lt_one.trans_le hR
  have hHp := zero_lt_one.trans_le hH
  obtain ⟨hA,hx,hx'⟩ := components hR θ x
  obtain ⟨hB,_,_⟩ := components hR φ z
  obtain ⟨hd,hd'⟩ := offset hr hr' hl hθ hφ hclose hb
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hz : |⟪z,θ⟫| ≤ (2*R)*B := by
    refine (rotate hR hφ z θ hθ).trans (mul_le_mul_of_nonneg_right ?_ hB')
    linarith [mul_le_of_le_one_right hRp.le (unit_inner hφ hθ)]
  have hz' : |⟪z,J θ⟫| ≤ (2*H)*B := by
    have hJ : ‖J θ‖ = 1 := by rw [J, ComplexStructure.norm_J, hθ]
    refine (rotate hR hφ z _ hJ).trans (mul_le_mul_of_nonneg_right ?_ hB')
    linarith
  have ht : |⟪y,θ⟫|/R ≤ A + 2*B + 1 := by
    rw [div_le_iff₀ hRp]
    conv_lhs => rw [hy]
    exact (triangle x z d θ).trans ((add_le_add (add_le_add hx hz) hd).trans_eq
      (by change R*A+2*R*B+R = _; ring))
  have ht' : |⟪y,J θ⟫|/H ≤ A + 2*B + 2 := by
    rw [div_le_iff₀ hHp]
    conv_lhs => rw [hy]
    have hu : |⟪x,J θ⟫| ≤ H*A := hx'.trans (le_mul_of_one_le_left hA' hH)
    exact (triangle x z d _).trans ((add_le_add (add_le_add hu hz') hd').trans_eq (by ring))
  change 1+|⟪y,θ⟫|/R+|⟪y,J θ⟫|/H ≤ 12*A*B
  have ha : A ≤ A*B := le_mul_of_one_le_right hA' hB
  have hb' : B ≤ A*B := le_mul_of_one_le_left hB' hA
  have hc : 1 ≤ A := hA
  linarith only [ht,ht',ha,hb',hc]

end
end SedenionicHopf.PacketTubeGeometry
