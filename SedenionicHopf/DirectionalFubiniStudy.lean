import SedenionicHopf.FubiniStudyMetric

/-!
# Fubini--Study metric along complex directions

The directional Gram expression is identified with the actual normalized
Laplacian on every affine complex line.  This makes it independent of the
choice of nonzero holomorphic homogeneous lift in arbitrary complex source
dimension.
-/

namespace SedenionicHopf.DirectionalFubiniStudy

open Set
open FubiniStudyMetric

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The directional Gram expression from the actual complex Fréchet derivative. -/
def directionalMetric (F : V → E) (x u : V) : ℝ :=
  (‖fderiv ℂ F x u‖ ^ 2 * ‖F x‖ ^ 2 -
      ‖@inner ℂ E _ (F x) (fderiv ℂ F x u)‖ ^ 2) /
    (Real.pi * ‖F x‖ ^ 4)

/-- Positivity of the directional expression follows from Cauchy--Schwarz. -/
theorem directionalMetric_nonneg (F : V → E) (x u : V) :
    0 ≤ directionalMetric F x u := by
  exact div_nonneg (FubiniStudyPotential.gram_nonneg (F x) (fderiv ℂ F x u))
    (mul_nonneg Real.pi_pos.le (pow_nonneg (norm_nonneg _) _))

@[simp]
theorem directionalMetric_zero (F : V → E) (x : V) :
    directionalMetric F x 0 = 0 := by
  simp [directionalMetric]

/-- Restriction to an affine complex line is holomorphic on the actual preimage
of the source domain. -/
theorem differentiableOn_affine_line {F : V → E} {U : Set V}
    (hF : DifferentiableOn ℂ F U) (x u : V) :
    DifferentiableOn ℂ (fun ζ : ℂ => F (x + ζ • u))
      ((fun ζ : ℂ => x + ζ • u) ⁻¹' U) := by
  have hline : Differentiable ℂ (fun ζ : ℂ => x + ζ • u) :=
    (differentiable_id.smul_const u).const_add x
  exact hF.comp hline.differentiableOn (fun _ h => h)

variable [CompleteSpace E]

/-- At every parameter of an affine complex line, the actual planar density
equals the directional expression at the corresponding source point. -/
theorem metricDensity_affine_line_eq {F : V → E} {U : Set V} {x u : V} {t : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hxt : x + t • u ∈ U) (h0 : F (x + t • u) ≠ 0) :
    metricDensity (fun ζ : ℂ => F (x + ζ • u)) t =
      directionalMetric F (x + t • u) u := by
  let γ : ℂ → V := fun ζ => x + ζ • u
  have hγ : Differentiable ℂ γ := (differentiable_id.smul_const u).const_add x
  have hW : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hFγ : DifferentiableOn ℂ (F ∘ γ) (γ ⁻¹' U) :=
    hF.comp hγ.differentiableOn (fun _ h => h)
  have hdγ : HasDerivAt γ u t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const u).const_add x
  have hd : HasDerivAt (F ∘ γ) (fderiv ℂ F (γ t) u) t :=
    (hF.differentiableAt (hU.mem_nhds hxt)).hasFDerivAt.comp_hasDerivAt t hdγ
  change metricDensity (F ∘ γ) t = _
  rw [metricDensity_eq_gram hW hFγ hxt h0, hd.deriv]
  rfl

/-- The normalized real Laplacian along a line through `x` computes the
directional metric at `x`. -/
theorem metricDensity_line_eq {F : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hx : x ∈ U) (h0 : F x ≠ 0)
    (u : V) :
    metricDensity (fun ζ : ℂ => F (x + ζ • u)) 0 = directionalMetric F x u := by
  simpa only [zero_smul, add_zero] using
    (metricDensity_affine_line_eq (x := x) (u := u) (t := 0) hU hF
      (by simpa using hx) (by simpa using h0))

/-- Equality of actual projective maps makes the directional metric independent
of the chosen nonzero holomorphic lift. -/
theorem directionalMetric_eq_of_projectivization_eq {F G : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (hF0 : ∀ w ∈ U, F w ≠ 0) (hG0 : ∀ w ∈ U, G w ≠ 0)
    (hproj : ∀ w (hw : w ∈ U),
      Projectivization.mk ℂ (F w) (hF0 w hw) = Projectivization.mk ℂ (G w) (hG0 w hw))
    (hx : x ∈ U) (u : V) : directionalMetric F x u = directionalMetric G x u := by
  rw [← metricDensity_line_eq hU hF hx (hF0 x hx) u,
    ← metricDensity_line_eq hU hG hx (hG0 x hx) u]
  let γ : ℂ → V := fun ζ => x + ζ • u
  have hγ : Differentiable ℂ γ := (differentiable_id.smul_const u).const_add x
  exact metricDensity_eq_of_projectivization_eq (hU.preimage hγ.continuous)
    (differentiableOn_affine_line hF x u) (differentiableOn_affine_line hG x u)
    (fun ζ hζ => hF0 (γ ζ) hζ) (fun ζ hζ => hG0 (γ ζ) hζ)
    (fun ζ hζ => hproj (γ ζ) hζ) (by simpa [γ] using hx)

/-- A nonzero holomorphic scalar factor preserves every complex directional metric. -/
theorem directionalMetric_smul {a : V → ℂ} {F : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (ha : DifferentiableOn ℂ a U) (hF : DifferentiableOn ℂ F U)
    (hx : x ∈ U) (ha0 : a x ≠ 0) (hF0 : F x ≠ 0) (u : V) :
    directionalMetric (fun w => a w • F w) x u = directionalMetric F x u := by
  rw [← metricDensity_line_eq hU (ha.smul hF) hx (smul_ne_zero ha0 hF0) u,
    ← metricDensity_line_eq hU hF hx hF0 u]
  let γ : ℂ → V := fun ζ => x + ζ • u
  have hγ : Differentiable ℂ γ := (differentiable_id.smul_const u).const_add x
  exact metricDensity_smul (hU.preimage hγ.continuous)
    (ha.comp hγ.differentiableOn (fun _ h => h)) (differentiableOn_affine_line hF x u)
    (by simpa [γ] using hx) (by simpa [γ] using ha0) (by simpa [γ] using hF0)

/-- The explicit exponential gauge preserves the actual metric in every complex direction. -/
theorem directionalMetric_gauge (a : ℝ) {H : V → ℂ} {F : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hH : DifferentiableOn ℂ H U) (hF : DifferentiableOn ℂ F U)
    (hx : x ∈ U) (h0 : F x ≠ 0) (u : V) :
    directionalMetric (HolomorphicGauge.gauge a H F) x u = directionalMetric F x u :=
  directionalMetric_smul hU ((hH.const_sub (-(a : ℂ) / 2)).cexp) hF hx
    (Complex.exp_ne_zero _) h0 u

end
end SedenionicHopf.DirectionalFubiniStudy
