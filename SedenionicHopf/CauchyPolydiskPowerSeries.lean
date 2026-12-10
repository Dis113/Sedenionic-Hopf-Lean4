import SedenionicHopf.CauchyBoundaryOperator
import SedenionicHopf.CauchyPolydiskAnalytic

/-!
# Analyticity of the actual several variable Cauchy integral

The Cauchy kernel is the inverse of an element of the Banach algebra of
continuous functions on the compact polytorus.  Applying the continuous
linear contour operator therefore produces an actual Fréchet power series.
-/

namespace SedenionicHopf.CauchyPolydiskPowerSeries

open Complex Metric Set CauchyPolydisk CauchyBoundaryOperator
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coordinate inclusion of the polytorus into the finite complex product. -/
def torusPoint (n : ℕ) (R : ℝ) : C(Torus n R, Space n) :=
  ⟨fun ζ j => (ζ j : ℂ), by fun_prop⟩

theorem torusPoint_mem (n : ℕ) (R : ℝ) (ζ : Torus n R) :
    torusPoint n R ζ ∈ closedPolydisk n R := by
  intro j
  exact le_of_eq (by simpa only [mem_sphere, dist_zero_right] using (ζ j).property)

/-- The boundary values of a continuous input on the closed polydisk. -/
def boundaryData (n : ℕ) (R : ℝ) (f : Space n → E)
    (hf : ContinuousOn f (closedPolydisk n R)) : C(Torus n R, E) :=
  ⟨fun ζ => f (torusPoint n R ζ),
    hf.comp_continuous (torusPoint n R).continuous (torusPoint_mem n R)⟩

/-- Scalar constants embedded continuously and linearly into boundary data. -/
def constantLinear (n : ℕ) (R : ℝ) : ℂ →L[ℂ] C(Torus n R, ℂ) where
  toFun := ContinuousMap.const (Torus n R)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_const'

/-- One boundary coordinate as a continuous scalar function. -/
def boundaryCoordinate (n : ℕ) (R : ℝ) (j : Fin n) : C(Torus n R, ℂ) :=
  ⟨fun ζ => (ζ j : ℂ), by fun_prop⟩

/-- The common denominator of the several variable Cauchy kernel. -/
def denominator (n : ℕ) (R : ℝ) (z : Space n) : C(Torus n R, ℂ) :=
  ∏ j : Fin n, (boundaryCoordinate n R j - constantLinear n R (z j))

@[simp]
theorem denominator_apply (n : ℕ) (R : ℝ) (z : Space n) (ζ : Torus n R) :
    denominator n R z ζ = ∏ j : Fin n, ((ζ j : ℂ) - z j) := by
  simp [denominator, boundaryCoordinate, constantLinear]

theorem analyticAt_denominator (n : ℕ) (R : ℝ) (z : Space n) :
    AnalyticAt ℂ (denominator n R) z := by
  apply Finset.analyticAt_prod
  intro j _
  exact analyticAt_const.sub
    (((constantLinear n R).analyticAt _).comp
      ((show Space n →L[ℂ] ℂ from ContinuousLinearMap.proj j).analyticAt z))

theorem isUnit_denominator (n : ℕ) {R : ℝ} {z : Space n}
    (hz : z ∈ polydisk n R) : IsUnit (denominator n R z) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro ζ
  rw [denominator_apply]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ h
  have heq : (ζ j : ℂ) = z j := sub_eq_zero.mp h
  have hnorm : ‖(ζ j : ℂ)‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using (ζ j).property
  rw [heq] at hnorm
  exact (ne_of_lt (hz j)) hnorm

theorem inverse_denominator_apply (n : ℕ) {R : ℝ} {z : Space n}
    (hz : z ∈ polydisk n R) (ζ : Torus n R) :
    Ring.inverse (denominator n R z) ζ = (∏ j : Fin n, ((ζ j : ℂ) - z j))⁻¹ := by
  have hc := congrArg (fun F : C(Torus n R, ℂ) => F ζ)
    (Ring.inverse_mul_cancel (denominator n R z) (isUnit_denominator n hz))
  change Ring.inverse (denominator n R z) ζ * denominator n R z ζ = 1 at hc
  rw [denominator_apply] at hc
  exact eq_inv_of_mul_eq_one_left hc

/-- Multiplication of scalar boundary data by a fixed vector valued boundary
function is a continuous complex linear map. -/
def multiplyData {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X, E)) : C(X, ℂ) →L[ℂ] C(X, E) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun x => g x • F x, g.continuous.smul F.continuous⟩
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [smul_smul] }
    ‖F‖ (by
      intro g
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro x
      change ‖g x • F x‖ ≤ ‖F‖ * ‖g‖
      rw [norm_smul, mul_comm ‖F‖]
      exact mul_le_mul (g.norm_coe_le_norm x) (F.norm_coe_le_norm x)
        (norm_nonneg _) (norm_nonneg _))

/-- The analytic boundary representation of the iterated Cauchy projection. -/
def analyticProjection (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (F : C(Torus n R, E))
    (z : Space n) : E :=
  integrate R hR n (multiplyData F (Ring.inverse (denominator n R z)))

theorem analyticOnNhd_analyticProjection [CompleteSpace E] (n : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (F : C(Torus n R, E)) :
    AnalyticOnNhd ℂ (analyticProjection n R hR F) (polydisk n R) := by
  intro z hz
  have hi : AnalyticAt ℂ (fun w => Ring.inverse (denominator n R w)) z :=
    (analyticOnNhd_inverse _ (isUnit_denominator n hz)).comp
      (analyticAt_denominator n R z)
  exact ((integrate R hR n).analyticAt _).comp (((multiplyData F).analyticAt _).comp hi)

/-- Restriction of boundary data with the first coordinate held fixed. -/
def boundarySlice {n : ℕ} {R : ℝ} (F : C(Torus (n + 1) R, E)) (ζ : Circle R) :
    C(Torus n R, E) := curryLinear (precomposeLinear (consMap n R) F) ζ

@[simp]
theorem boundarySlice_apply {n : ℕ} {R : ℝ}
    (F : C(Torus (n + 1) R, E)) (ζ : Circle R) (η : Torus n R) :
    boundarySlice F ζ η = F (Fin.cons ζ η) := rfl

private theorem kernel_slice {n : ℕ} {R : ℝ} {z : Space (n + 1)}
    (hz : z ∈ polydisk (n + 1) R) (F : C(Torus (n + 1) R, E)) (ζ : Circle R) :
    boundarySlice (multiplyData F (Ring.inverse (denominator (n + 1) R z))) ζ =
      ((ζ : ℂ) - z 0)⁻¹ •
        multiplyData (boundarySlice F ζ) (Ring.inverse (denominator n R (Fin.tail z))) := by
  ext η
  change Ring.inverse (denominator (n + 1) R z) (Fin.cons ζ η) • F (Fin.cons ζ η) =
    ((ζ : ℂ) - z 0)⁻¹ •
      (Ring.inverse (denominator n R (Fin.tail z)) η • F (Fin.cons ζ η))
  rw [inverse_denominator_apply _ hz,
    inverse_denominator_apply _ (tail_mem_polydisk hz), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_inv_rev, smul_smul]
  congr 1
  exact mul_comm _ _

/-- The Banach algebra expression is exactly the literal recursive contour
projection whenever its boundary data agree with the input on the polytorus. -/
theorem analyticProjection_eq_projection (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : C(Torus n R, E)) (f : Space n → E)
    (hF : ∀ ζ, F ζ = f (torusPoint n R ζ)) {z : Space n}
    (hz : z ∈ polydisk n R) :
    analyticProjection n R hR F z = CauchyPolydisk.projection n R f z := by
  induction n with
  | zero =>
      have hd : denominator 0 R z = 1 := by ext; simp
      simp only [analyticProjection, hd, Ring.inverse_one, integrate]
      change (1 : ℂ) • F (fun j : Fin 0 => Fin.elim0 j) = f z
      rw [one_smul, hF]
      congr 1
      exact Subsingleton.elim _ _
  | succ n ih =>
      change contour R hR
        (((integrate R hR n).compLeftContinuousCompact (Circle R))
          (curryLinear (precomposeLinear (consMap n R)
            (multiplyData F (Ring.inverse (denominator (n + 1) R z)))))) = _
      rw [contour_apply, CauchyPolydisk.projection_succ, CauchyProjection.projection]
      congr 1
      apply circleIntegral.integral_congr hR
      intro ζ hζ
      rw [show boundaryExtend
          (((integrate R hR n).compLeftContinuousCompact (Circle R))
            (curryLinear (precomposeLinear (consMap n R)
              (multiplyData F (Ring.inverse (denominator (n + 1) R z)))))) ζ =
          integrate R hR n
            (boundarySlice (multiplyData F (Ring.inverse (denominator (n + 1) R z)))
              ⟨ζ, hζ⟩) by simp only [boundaryExtend, dif_pos hζ]; rfl]
      rw [kernel_slice hz, map_smul]
      congr 1
      apply ih (boundarySlice F ⟨ζ, hζ⟩) (fun w => f (Fin.cons ζ w))
      · intro η
        rw [boundarySlice_apply, hF]
        congr 1
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      · exact tail_mem_polydisk hz

/-- Genuine Fréchet analyticity of the existing iterated Cauchy projection. -/
theorem analyticOnNhd_projection [CompleteSpace E] (n : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {f : Space n → E} (hf : ContinuousOn f (closedPolydisk n R)) :
    AnalyticOnNhd ℂ (CauchyPolydisk.projection n R f) (polydisk n R) := by
  have ha := analyticOnNhd_analyticProjection n hR (boundaryData n R f hf)
  intro z hz
  apply (ha z hz).congr
  have hp := CauchyPolydiskAnalytic.isOpen_polydisk n R
  filter_upwards [hp.mem_nhds hz] with w hw
  exact analyticProjection_eq_projection n hR (boundaryData n R f hf) f (fun _ => rfl) hw

end
end SedenionicHopf.CauchyPolydiskPowerSeries
