import SedenionicHopf.ProjectedCovector
import SedenionicHopf.ControlledCovectorGauge
import SedenionicHopf.CauchyPolydiskAnalytic

/-!
# The quantitative Cauchy and radial gauge step of Lemma 20.3

Starting from a given nonzero analytic homogeneous lift, a small actual
mixed Hessian produces an explicit holomorphic covector by iterated
boundary Cauchy integrals. Its actual radial integral defines a nonzero
scalar gauge. The resulting lift represents the same projective map and
has logarithmic-norm error at most `8 (2^n - 1) R^2 η` on the Euclidean ball.

This closes the conditional small-Hessian normalization step. The preceding
uniform mean-deficit estimate and global construction of a homogeneous
lift on the required polydisk remain separate obligations in Lemma 20.3.
-/

namespace SedenionicHopf.Chapter20CauchyGauge

open Complex Metric Set
open WirtingerCovector MixedComplexHessian EuclideanWirtinger ProjectedCovector
open ControlledHolomorphicGauge

noncomputable section

/-- The smaller Euclidean ball belongs to every open domain containing
the required closed coordinate polydisk of radius `2R`. -/
theorem ball_subset_domain (n : ℕ) {R : ℝ} (hR : 0 < R) {U : Set (Source n)}
    (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U) : ball 0 R ⊆ U := by
  intro x hx
  apply hpoly
  exact euclideanClosedPolydisk_mono (by linarith : R ≤ 2 * R)
    (ball_subset_closedPolydisk n R hx)

/-- The actual Cauchy projection of the covector is complex `C¹` on the
smaller Euclidean ball. Holomorphicity of the input covector is not assumed. -/
theorem contDiffOn_projectedCovector (n : ℕ) {U : Set (Source n)}
    (hU : IsOpen U) {v : Source n → ℝ} (hv : ContDiffOn ℝ 2 v U)
    {R : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U) :
    ContDiffOn ℂ 1 (projectedCovector n R v) (ball 0 R) := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  have hP : CauchyPolydisk.closedPolydisk n (2 * R) ⊆ e.symm ⁻¹' U := by
    intro x hx
    exact hpoly ((equiv_symm_mem_closedPolydisk_iff x).mpr hx)
  have hc : ContinuousOn (coordinateCovector v) (CauchyPolydisk.closedPolydisk n (2 * R)) :=
    (contDiffOn_coordinateCovector hU hv).continuousOn.mono hP
  have hproj := CauchyPolydiskAnalytic.contDiffOn_projection n
    (by positivity : 0 ≤ 2 * R) hc
  have hm : MapsTo e (ball (0 : Source n) R) (CauchyPolydisk.polydisk n (2 * R)) := by
    intro x hx j
    exact (norm_coordinate_le x j).trans_lt
      ((mem_ball_zero_iff.mp hx).trans (by linarith : R < 2 * R))
  exact hproj.comp e.contDiff.contDiffOn hm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Actual real smoothness of the logarithmic squared norm on an arbitrary
open domain where the analytic homogeneous vector does not vanish. -/
theorem contDiffOn_potentialError {n : ℕ} {F : Source n → E} {U : Set (Source n)}
    (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ x ∈ U, F x ≠ 0) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (potentialError F) U := by
  have hc : ContDiffOn ℝ k F U :=
    (hF.contDiffOn_of_completeSpace (n := k)).restrict_scalars ℝ
  have hn : ContDiffOn ℝ k (fun x => Real.log (‖F x‖ ^ 2)) U :=
    (hc.norm_sq ℂ).log (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 x hx)))
  exact hn.sub (contDiffOn_const.mul (contDiff_norm_sq ℂ).contDiffOn)

/-- The fully specified Cauchy/radial gauge. Both the covector and its
holomorphic radial potential are explicitly constructed from `F`. -/
def cauchyGauge (n : ℕ) (R : ℝ) (F : Source n → E) : Source n → E :=
  radialGauge F (projectedCovector n R (potentialError F))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- The explicit gauge preserves nonvanishing. -/
theorem cauchyGauge_ne_zero {n : ℕ} (R : ℝ) {F : Source n → E} {x : Source n}
    (h0 : F x ≠ 0) : cauchyGauge n R F x ≠ 0 :=
  radialGauge_ne_zero _ h0

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- The explicit gauge represents the same actual projective point. -/
theorem projectivization_cauchyGauge {n : ℕ} (R : ℝ) {F : Source n → E} {x : Source n}
    (h0 : F x ≠ 0) :
    Projectivization.mk ℂ (cauchyGauge n R F x) (cauchyGauge_ne_zero R h0) =
      Projectivization.mk ℂ (F x) h0 :=
  projectivization_radialGauge _ h0

/-- Holomorphicity of the constructed homogeneous lift on the smaller ball. -/
theorem differentiableOn_cauchyGauge (n : ℕ) {U : Set (Source n)} (hU : IsOpen U)
    {F : Source n → E} (hF : AnalyticOnNhd ℂ F U) (h0 : ∀ x ∈ U, F x ≠ 0)
    {R : ℝ} (hR : 0 < R) (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U) :
    DifferentiableOn ℂ (cauchyGauge n R F) (ball 0 R) :=
  ControlledCovectorGauge.differentiableOn_radialGauge
    (hF.differentiableOn.mono (ball_subset_domain n hR hpoly))
    (contDiffOn_projectedCovector n hU (contDiffOn_potentialError hF h0 2) hR hpoly)

/-- The complete quantitative normalization estimate from a bound on the
actual mixed Hessian. There is no supplied approximation field or output
potential identity among the hypotheses. -/
theorem abs_log_norm_sq_cauchyGauge_sub_le (n : ℕ) {U : Set (Source n)}
    (hU : IsOpen U) {F : Source n → E} (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ x ∈ U, F x ≠ 0) {R η : ℝ} (hR : 0 < R)
    (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U) (hη : 0 ≤ η)
    (hH : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ j : Fin n, ∀ w : Source n,
      ‖mixedHessian (potentialError F) x (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ η * ‖w‖)
    {z : Source n} (hz : z ∈ ball 0 R) :
    |Real.log (‖cauchyGauge n R F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤
      8 * ((2 : ℝ) ^ n - 1) * R ^ 2 * η := by
  have hsub := ball_subset_domain n hR hpoly
  have hv := contDiffOn_potentialError hF h0 2
  have hg := contDiffOn_projectedCovector n hU hv hR hpoly
  have he := ControlledCovectorGauge.abs_log_norm_sq_radialGauge_sub_le
    (hF.mono hsub) (fun x hx => h0 x (hsub hx)) hg
    (fun x hx => norm_covector_sub_projectedCovector_le n hU hv hR hpoly hη hH hx) hz
  have hp : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hK : 0 ≤ 2 * (4 * R * ((2 : ℝ) ^ n - 1) * η) := by positivity
  calc
    _ ≤ (2 * (4 * R * ((2 : ℝ) ^ n - 1) * η)) * ‖z‖ := he
    _ ≤ (2 * (4 * R * ((2 : ℝ) ^ n - 1) * η)) * R :=
      mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hK
    _ = _ := by ring

/-- A constructed holomorphic lift with controlled Gaussian norm, for a
given analytic homogeneous lift with a small actual mixed Hessian. -/
theorem exists_controlled_lift_of_mixed_hessian (n : ℕ) {U : Set (Source n)}
    (hU : IsOpen U) {F : Source n → E} (hF : AnalyticOnNhd ℂ F U)
    (h0 : ∀ x ∈ U, F x ≠ 0) {R η : ℝ} (hR : 0 < R)
    (hpoly : euclideanClosedPolydisk n (2 * R) ⊆ U) (hη : 0 ≤ η)
    (hH : ∀ x ∈ euclideanClosedPolydisk n (2 * R), ∀ j : Fin n, ∀ w : Source n,
      ‖mixedHessian (potentialError F) x (EuclideanSpace.single j (1 : ℂ)) w‖ ≤ η * ‖w‖) :
    ∃ G : Source n → E, ∃ hG : ∀ z ∈ ball (0 : Source n) R, G z ≠ 0,
      DifferentiableOn ℂ G (ball 0 R) ∧
      (∀ z (hz : z ∈ ball (0 : Source n) R),
        Projectivization.mk ℂ (G z) (hG z hz) =
          Projectivization.mk ℂ (F z) (h0 z (ball_subset_domain n hR hpoly hz))) ∧
      ∀ z ∈ ball (0 : Source n) R,
        |Real.log (‖G z‖ ^ 2) - Real.pi * ‖z‖ ^ 2| ≤
          8 * ((2 : ℝ) ^ n - 1) * R ^ 2 * η := by
  refine ⟨cauchyGauge n R F,
    (fun z hz => cauchyGauge_ne_zero R (h0 z (ball_subset_domain n hR hpoly hz))),
    differentiableOn_cauchyGauge n hU hF h0 hR hpoly, ?_, ?_⟩
  · intro z hz
    exact projectivization_cauchyGauge R (h0 z (ball_subset_domain n hR hpoly hz))
  · intro z hz
    exact abs_log_norm_sq_cauchyGauge_sub_le n hU hF h0 hR hpoly hη hH hz

end
end SedenionicHopf.Chapter20CauchyGauge
