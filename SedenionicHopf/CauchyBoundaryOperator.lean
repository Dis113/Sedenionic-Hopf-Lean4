import SedenionicHopf.CauchyPolydisk
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Analytic.Constructions

/-!
# Continuous linear integration on the distinguished boundary

The operator in this file integrates actual continuous boundary data.  Its
continuous linear structure allows analytic parameter dependence to be proved
in a Banach space before evaluating the contour integral.
-/

namespace SedenionicHopf.CauchyBoundaryOperator

open Complex Metric Set
open scoped Topology

noncomputable section

abbrev Circle (R : ℝ) := sphere (0 : ℂ) R
abbrev Torus (n : ℕ) (R : ℝ) := Fin n → Circle R

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Extend boundary data by zero away from the integration circle. -/
def boundaryExtend {R : ℝ} (f : C(Circle R, E)) (z : ℂ) : E :=
  by
    classical
    exact if h : z ∈ sphere (0 : ℂ) R then f ⟨z, h⟩ else 0

omit [NormedSpace ℂ E] in
@[simp]
theorem boundaryExtend_coe {R : ℝ} (f : C(Circle R, E)) (z : Circle R) :
    boundaryExtend f z = f z := by
  simp [boundaryExtend, z.property]

omit [NormedSpace ℂ E] in
theorem continuousOn_boundaryExtend {R : ℝ} (f : C(Circle R, E)) :
    ContinuousOn (boundaryExtend f) (sphere (0 : ℂ) R) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun z : Circle R => boundaryExtend f z)
  simpa only [Set.restrict_apply, boundaryExtend_coe] using f.continuous

omit [NormedSpace ℂ E] in
private theorem boundaryExtend_add {R : ℝ} (f g : C(Circle R, E)) :
    boundaryExtend (f + g) = boundaryExtend f + boundaryExtend g := by
  funext z
  simp only [boundaryExtend, Pi.add_apply]
  split_ifs <;> simp

private theorem boundaryExtend_smul {R : ℝ} (a : ℂ) (f : C(Circle R, E)) :
    boundaryExtend (a • f) = a • boundaryExtend f := by
  funext z
  simp only [boundaryExtend, Pi.smul_apply]
  split_ifs <;> simp

/-- The literal normalized contour integral, as a complex linear map. -/
def contourLinear (R : ℝ) (hR : 0 ≤ R) : C(Circle R, E) →ₗ[ℂ] E where
  toFun f := (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ ζ in C(0, R), boundaryExtend f ζ
  map_add' f g := by
    rw [boundaryExtend_add]
    change (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ ζ in C(0, R), boundaryExtend f ζ + boundaryExtend g ζ) = _
    rw [circleIntegral.integral_add
      ((continuousOn_boundaryExtend f).circleIntegrable hR)
      ((continuousOn_boundaryExtend g).circleIntegrable hR), smul_add]
  map_smul' a f := by
    rw [boundaryExtend_smul]
    change (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ ζ in C(0, R), a • boundaryExtend f ζ) = _
    rw [circleIntegral.integral_smul]
    exact smul_comm _ _ _

/-- Normalized contour integration is bounded by the radius times the
supremum norm. -/
theorem norm_contourLinear_le (R : ℝ) (hR : 0 ≤ R)
    (f : C(Circle R, E)) : ‖contourLinear R hR f‖ ≤ R * ‖f‖ := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR
  intro z hz
  simpa only [boundaryExtend, dif_pos hz] using f.norm_coe_le_norm ⟨z, hz⟩

/-- Normalized contour integration on the Banach space of boundary data. -/
def contour (R : ℝ) (hR : 0 ≤ R) : C(Circle R, E) →L[ℂ] E :=
  (contourLinear R hR).mkContinuous R (norm_contourLinear_le R hR)

@[simp]
theorem contour_apply (R : ℝ) (hR : 0 ≤ R) (f : C(Circle R, E)) :
    contour R hR f = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ ζ in C(0, R), boundaryExtend f ζ := rfl

/-- Integrating a restriction gives the same literal contour integral. -/
theorem contour_restrict {R : ℝ} (hR : 0 ≤ R) {f : ℂ → E}
    (hf : ContinuousOn f (sphere (0 : ℂ) R)) :
    contour R hR ⟨fun ζ : Circle R => f ζ,
      continuousOn_iff_continuous_restrict.mp hf⟩ =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), f ζ := by
  rw [contour_apply]
  congr 1
  apply circleIntegral.integral_congr hR
  intro z hz
  simp only [boundaryExtend, dif_pos hz, ContinuousMap.coe_mk]

/-- Curry a continuous function while retaining its complex linear structure. -/
def curryLinear {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    C(X × Y, E) →L[ℂ] C(X, C(Y, E)) where
  toFun := ContinuousMap.curry
  map_add' f g := by ext x y; rfl
  map_smul' a f := by ext x y; rfl
  cont := ContinuousMap.continuous_curry

/-- Precompose continuous functions by a fixed continuous map. -/
def precomposeLinear {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (g : C(X, Y)) :
    C(Y, E) →L[ℂ] C(X, E) where
  toFun f := f.comp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.compRightContinuousMap E g).continuous

/-- Split the first coordinate of the distinguished boundary. -/
def consMap (n : ℕ) (R : ℝ) : C(Circle R × Torus n R, Torus (n + 1) R) :=
  ⟨fun p => Fin.cons p.1 p.2, by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using (continuous_fst : Continuous (fun p : Circle R × Torus n R => p.1))
    · simpa using ((continuous_apply j).comp continuous_snd :
        Continuous (fun p : Circle R × Torus n R => p.2 j))⟩

/-- Literal iterated normalized contour integration over the polytorus. -/
def integrate (R : ℝ) (hR : 0 ≤ R) : (n : ℕ) → C(Torus n R, E) →L[ℂ] E
  | 0 => ContinuousMap.evalCLM (R := ℂ) (fun j : Fin 0 => (Fin.elim0 j : Circle R))
  | n + 1 => (contour R hR).comp
      (((integrate R hR n).compLeftContinuousCompact (Circle R)).comp
        (curryLinear.comp (precomposeLinear (consMap n R))))

end
end SedenionicHopf.CauchyBoundaryOperator
