import SedenionicHopf.ComplexHarmonic
import SedenionicHopf.LaplacianCalculus
import SedenionicHopf.FubiniStudyPotential
import SedenionicHopf.FubiniStudyMetric
import SedenionicHopf.DirectionalFubiniStudy
import SedenionicHopf.HolomorphicGauge
import SedenionicHopf.HolomorphicPolarization
import SedenionicHopf.ProjectiveHolomorphic
import SedenionicHopf.ControlledHolomorphicGauge
import SedenionicHopf.CauchyProjectionError

/-!
# Holomorphic gauges and the exact flat-metric obstruction in Chapter 20

The flat error is computed from the actual logarithmic Euclidean norm.
If its actual real Laplacian vanishes, its Wirtinger derivative is
holomorphic and its radial integral supplies a specific correcting gauge.
The resulting finite-dimensional flat lift contradicts the proved
holomorphic polarization and exponential-kernel rank obstruction.

This closes the qualitative flat-metric argument in every positive complex
source dimension, in the proved local affine-chart model of projective
holomorphicity. It does not assert the small-deficit or global-lift
construction required by Lemma 20.3.
-/

namespace SedenionicHopf.Chapter20HolomorphicGauge

open ComplexHarmonic Metric

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]

/-- Error of the actual logarithmic norm from the Euclidean quadratic potential. -/
def flatPotentialError (F : V → E) (z : V) : ℝ :=
  Real.log (‖F z‖ ^ 2) - Real.pi * ‖z‖ ^ 2

section Disk

variable [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The specific flat correcting gauge obtained from the real potential. -/
def normalizedLift (F : ℂ → E) : ℂ → E :=
  HolomorphicGauge.gauge (flatPotentialError F 0)
    (harmonicPrimitive (flatPotentialError F)) F

/-- Holomorphic nonzero coordinates give the required actual real `C²` potential. -/
theorem contDiffOn_flatPotentialError {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0) :
    ContDiffOn ℝ 2 (flatPotentialError F) (ball 0 R) := by
  intro z hz
  exact ((FubiniStudyPotential.contDiffAt_potential isOpen_ball hF hz (h0 z hz) 2).sub
    (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)).contDiffWithinAt

/-- A flat actual projective potential makes the stated error harmonic. -/
theorem laplacian_flatPotentialError_eq_zero {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hflat : ∀ z ∈ ball 0 R,
      laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi)
    {z : ℂ} (hz : z ∈ ball 0 R) : laplacian (flatPotentialError F) z = 0 := by
  change laplacian (fun x => FubiniStudyPotential.potential F x - Real.pi * ‖x‖ ^ 2) z = 0
  rw [LaplacianCalculus.laplacian_sub_pi_norm_sq
    (FubiniStudyPotential.contDiffAt_potential isOpen_ball hF hz (h0 z hz) 2),
    hflat z hz, sub_self]

/-- The concrete normalized lift is holomorphic. -/
theorem differentiableOn_normalizedLift {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hflat : ∀ z ∈ ball 0 R,
      laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi) :
    DifferentiableOn ℂ (normalizedLift F) (ball 0 R) :=
  HolomorphicGauge.differentiableOn_gauge _
    (differentiableOn_harmonicPrimitive (contDiffOn_flatPotentialError hF h0)
      (fun _ hz => laplacian_flatPotentialError_eq_zero hF h0 hflat hz)) hF

/-- The concrete normalization has exactly the desired logarithmic norm. -/
theorem log_norm_sq_normalizedLift {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hflat : ∀ z ∈ ball 0 R,
      laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    Real.log (‖normalizedLift F z‖ ^ 2) = Real.pi * ‖z‖ ^ 2 := by
  have he := eq_re_harmonicPrimitive (contDiffOn_flatPotentialError hF h0)
    (fun _ hx => laplacian_flatPotentialError_eq_zero hF h0 hflat hx) hz
  rw [normalizedLift, HolomorphicGauge.log_norm_sq_gauge _ _ (h0 z hz)]
  dsimp only [flatPotentialError] at he ⊢
  linarith

/-- The actual squared norm of the normalized lift is the Gaussian flat diagonal. -/
theorem norm_sq_normalizedLift {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hflat : ∀ z ∈ ball 0 R,
      laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖normalizedLift F z‖ ^ 2 = Real.exp (Real.pi * ‖z‖ ^ 2) := by
  have hn : normalizedLift F z ≠ 0 := HolomorphicGauge.gauge_ne_zero _ _ (h0 z hz)
  have he := congrArg Real.exp (log_norm_sq_normalizedLift hF h0 hflat hz)
  rwa [Real.exp_log (pow_pos (norm_pos_iff.mpr hn) 2)] at he

omit [CompleteSpace E] in
/-- The correction preserves the actual homogeneous projective point. -/
theorem projectivization_normalizedLift {F : ℂ → E} {z : ℂ} (h0 : F z ≠ 0) :
    Projectivization.mk ℂ (normalizedLift F z) (HolomorphicGauge.gauge_ne_zero _ _ h0) =
      Projectivization.mk ℂ (F z) h0 :=
  HolomorphicGauge.projectivization_gauge _ _ h0

/-- Flatness of the actual logarithmic potential constructs a nonzero holomorphic
lift with exactly Gaussian norm and the same projective values. -/
theorem exists_normalized_flat_lift {F : ℂ → E} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hflat : ∀ z ∈ ball 0 R,
      laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi) :
    ∃ G : ℂ → E, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ z (hz : z ∈ ball 0 R), ∃ hG : G z ≠ 0,
        ‖G z‖ ^ 2 = Real.exp (Real.pi * ‖z‖ ^ 2) ∧
          Projectivization.mk ℂ (G z) hG = Projectivization.mk ℂ (F z) (h0 z hz) := by
  refine ⟨normalizedLift F, differentiableOn_normalizedLift hF h0 hflat, ?_⟩
  intro z hz
  exact ⟨HolomorphicGauge.gauge_ne_zero _ _ (h0 z hz),
    norm_sq_normalizedLift hF h0 hflat hz, projectivization_normalizedLift (h0 z hz)⟩

end Disk

/-- No finite homogeneous holomorphic coordinates have a flat actual
Fubini--Study potential on a nonempty complex disk. -/
theorem no_flat_projective_potential_on_disk (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ F : ℂ → EuclideanSpace ℂ (Fin d),
      DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball 0 R, F z ≠ 0) ∧
      (∀ z ∈ ball 0 R,
        laplacian (FubiniStudyPotential.potential F) z = 4 * Real.pi) := by
  rintro ⟨F, hF, h0, hflat⟩
  obtain ⟨G, hG, hdiag⟩ := exists_normalized_flat_lift hF h0 hflat
  apply HolomorphicPolarization.not_finite_flat_holomorphic_lift_on_disk R hR d
  refine ⟨fun z j => G z j, ?_, ?_⟩
  · intro j
    exact (PiLp.proj 2 (fun _ : Fin d => ℂ) j).differentiable.comp_differentiableOn hG
  · intro z hz
    obtain ⟨_, hn, _⟩ := hdiag z hz
    simpa only [PiLp.norm_sq_eq_of_L2] using hn

/-- A finite nonzero holomorphic homogeneous lift cannot have actual
Fubini--Study metric density identically one on any nonempty disk. -/
theorem no_flat_fubiniStudy_metric_on_disk (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ F : ℂ → EuclideanSpace ℂ (Fin d),
      DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball 0 R, F z ≠ 0) ∧
      (∀ z ∈ ball 0 R, FubiniStudyMetric.metricDensity F z = 1) := by
  rintro ⟨F, hF, h0, hflat⟩
  apply no_flat_projective_potential_on_disk R hR d
  refine ⟨F, hF, h0, ?_⟩
  intro z hz
  have h := hflat z hz
  unfold FubiniStudyMetric.metricDensity at h
  have hp : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  simpa only [one_mul] using (div_eq_iff hp).mp h

/-- Every finite nonzero holomorphic lift has a point where its actual
projective density differs from the flat value. This gives no quantitative size. -/
theorem exists_nonflat_point {R : ℝ} (hR : 0 < R) {d : ℕ}
    {F : ℂ → EuclideanSpace ℂ (Fin d)}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ z ∈ ball 0 R, F z ≠ 0) :
    ∃ z ∈ ball 0 R, FubiniStudyMetric.metricDensity F z ≠ 1 := by
  by_contra hn
  push_neg at hn
  exact no_flat_fubiniStudy_metric_on_disk R hR d ⟨F, hF, h0, hn⟩

/-- Restriction to one actual unit coordinate line rules out a flat
projective metric in every positive complex source dimension. The directional
metric is identified with the real Laplacian along that complex line. -/
theorem no_flat_projective_metric_on_ball (n : ℕ) [NeZero n]
    (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d),
      DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ x ∈ ball 0 R, F x ≠ 0) ∧
      (∀ x ∈ ball 0 R, ∀ u,
        DirectionalFubiniStudy.directionalMetric F x u = ‖u‖ ^ 2) := by
  rintro ⟨F, hF, h0, hflat⟩
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℂ)
  let line : ℂ → EuclideanSpace ℂ (Fin n) := fun z => z • e
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have hnorm (z : ℂ) : ‖line z‖ = ‖z‖ := by simp [line, norm_smul, he]
  have hline : Differentiable ℂ line := differentiable_id.smul_const e
  have hmaps : Set.MapsTo line (ball (0 : ℂ) R) (ball 0 R) := by
    intro z hz
    simpa only [mem_ball, dist_zero_right, hnorm] using hz
  apply no_flat_fubiniStudy_metric_on_disk R hR d
  refine ⟨fun z => F (line z), hF.comp hline.differentiableOn hmaps,
    fun z hz => h0 (line z) (hmaps hz), ?_⟩
  intro z hz
  have hbridge := DirectionalFubiniStudy.metricDensity_affine_line_eq
    (x := (0 : EuclideanSpace ℂ (Fin n))) (u := e) (t := z)
    isOpen_ball hF (by simpa only [zero_add] using hmaps hz)
    (by simpa only [zero_add] using h0 (line z) (hmaps hz))
  have hvalue : FubiniStudyMetric.metricDensity (fun w => F (line w)) z =
      DirectionalFubiniStudy.directionalMetric F (line z) e := by
    simpa only [line, zero_add] using hbridge
  rw [hvalue, hflat (line z) (hmaps hz) e, he]
  norm_num

/-- A finite nonzero holomorphic lift in positive source dimension has
an actual projective metric direction differing from the Euclidean metric. -/
theorem exists_nonflat_direction (n : ℕ) [NeZero n] {R : ℝ} (hR : 0 < R) {d : ℕ}
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d)}
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (h0 : ∀ x ∈ ball 0 R, F x ≠ 0) :
    ∃ x ∈ ball 0 R, ∃ u,
      DirectionalFubiniStudy.directionalMetric F x u ≠ ‖u‖ ^ 2 := by
  by_contra hn
  push_neg at hn
  exact no_flat_projective_metric_on_ball n R hR d ⟨F, hF, h0, hn⟩

/-- Intrinsic local projective flatness is impossible on a nonempty ball.
Only local holomorphic lifts are used; a global homogeneous lift on the
original ball is neither supplied nor selected. Local holomorphicity is
equivalent to the proved normalized affine-chart description. -/
theorem no_flat_projective_map_on_ball (n : ℕ) [NeZero n]
    (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
      ∀ x ∈ ball 0 R, ProjectiveHolomorphic.HasFlatMetricAt f x := by
  rintro ⟨f, hflat⟩
  have hzero : (0 : EuclideanSpace ℂ (Fin n)) ∈ ball 0 R := by simpa using hR
  obtain ⟨U, hU, hU0, F, hF, hF0, hrep⟩ :=
    (hflat 0 hzero).hasHolomorphicLiftAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter isOpen_ball).mem_nhds ⟨hU0, hzero⟩)
  apply no_flat_projective_metric_on_ball n r hr d
  refine ⟨F, hF.mono (fun x hx => (hsub hx).1),
    fun x hx => hF0 x (hsub hx).1, ?_⟩
  intro x hx
  exact (ProjectiveHolomorphic.hasFlatMetricAt_iff_of_lift
    hU (hsub hx).1 hF hF0 hrep).mp (hflat x (hsub hx).2)

/-- A locally holomorphic projective map has a nonflat point on every
nonempty ball. No quantitative mean-deficit conclusion is included. -/
theorem exists_nonflat_projective_point (n : ℕ) [NeZero n] {R : ℝ}
    (hR : 0 < R) {d : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → Projectivization ℂ (EuclideanSpace ℂ (Fin d)))
    (hhol : ∀ x ∈ ball 0 R, ProjectiveHolomorphic.HasHolomorphicLiftAt f x) :
    ∃ x ∈ ball 0 R, ProjectiveHolomorphic.HasHolomorphicLiftAt f x ∧
      ¬ ProjectiveHolomorphic.HasFlatMetricAt f x := by
  have hn : ¬ ∀ x ∈ ball 0 R, ProjectiveHolomorphic.HasFlatMetricAt f x :=
    fun h => no_flat_projective_map_on_ball n R hR d ⟨f, h⟩
  push_neg at hn
  obtain ⟨x, hx, hnf⟩ := hn
  exact ⟨x, hx, hhol x hx, hnf⟩

end
end SedenionicHopf.Chapter20HolomorphicGauge
