import SedenionicHopf.PatchWeight

/-!
# Two transverse one-dimensional decays

Integrate first along a tube. A nonzero slope gives the inverse
Jacobian of the transverse projection, independently of the offset
in the second coordinate.
-/

namespace SedenionicHopf.PacketTubeLine

open MeasureTheory Filter

noncomputable section

/-- One-dimensional decay used in place of a tube profile. -/
def decay (x : ℝ) : ℝ := ((1+|x|)^2)⁻¹

theorem nonneg (x : ℝ) : 0 ≤ decay x := by unfold decay; positivity

private theorem regular : Continuous decay := by
  unfold decay
  exact Continuous.inv₀ (by fun_prop) (by intro x; positivity)

private theorem finite : Integrable decay := by
  have hi := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  convert hi using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.norm_eq_abs]
  rfl

private theorem affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (fun x => decay (a*x+b)) ∧
    (∫ x, decay (a*x+b)) = |a|⁻¹ * ∫ x, decay x := by
  refine ⟨(finite.comp_add_right b).comp_smul ha, ?_⟩
  rw [Measure.integral_comp_mul_left (fun x => decay (x+b)) a,
    integral_add_right_eq_self, abs_inv, smul_eq_mul]

/-- Exact mass after a shear and two nonzero dilations. -/
theorem shear {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (b : ℝ → ℝ) (hb : Continuous b) :
    let f := fun z : ℝ × ℝ => decay (a*z.1 + b z.2) * decay (c*z.2)
    Integrable f ∧ (∫ z, f z) = |a|⁻¹ * |c|⁻¹ * (∫ x, decay x)^2 := by
  intro f
  have hs : Integrable (fun y => decay (c*y)) := finite.comp_smul hc
  have he (y : ℝ) : (∫ x, f (x,y)) = (|a|⁻¹ * ∫ x, decay x) * decay (c*y) := by
    simp only [f]
    rw [integral_mul_const, (affine ha _).2]
  have hm : Continuous f := regular.comp (by fun_prop : Continuous (fun z : ℝ × ℝ => a*z.1 + b z.2)) |>.mul
    (regular.comp (by fun_prop : Continuous (fun z : ℝ × ℝ => c*z.2)))
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun y => (affine ha (b y)).1.mul_const (decay (c*y))
    · have hn (z : ℝ × ℝ) : 0 ≤ f z := mul_nonneg (nonneg _) (nonneg _)
      simp_rw [Real.norm_of_nonneg (hn _), he]
      exact hs.const_mul _
  refine ⟨hi, (integral_prod_symm f hi).trans ?_⟩
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, smul_eq_mul]
  ring

end
end SedenionicHopf.PacketTubeLine
