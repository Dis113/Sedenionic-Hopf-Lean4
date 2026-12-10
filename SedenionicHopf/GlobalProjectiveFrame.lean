import SedenionicHopf.SmoothProjectiveFrame
import SedenionicHopf.UniformProjectiveLocal
import SedenionicHopf.FiniteDimensionalHolomorphic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Actual smooth homogeneous frames on bounded source regions

The intrinsic orthogonal projectors of a contractive projective map are
globally Lipschitz.  Their finite radial products construct a nonzero
smooth homogeneous frame near every prescribed closed ball.  Smoothness
is stated explicitly in terms of actual local representatives; the
holomorphic-to-smooth bridge is a separate theorem.
-/

namespace SedenionicHopf.GlobalProjectiveFrame

open Complex Set Metric Filter
open scoped ContDiff Topology NNReal
open UniformProjectiveChart SmoothProjectiveFrame

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- A smooth local homogeneous representative, including its actual
nonvanishing and equality in Mathlib projectivization. -/
def HasSmoothLiftAt (f : V → Projectivization ℂ E) (x : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
    ∃ F : V → E, ContDiffOn ℝ ∞ F U ∧
      ∃ h0 : ∀ y ∈ U, F y ≠ 0,
        ∀ y (hy : y ∈ U), Projectivization.mk ℂ (F y) (h0 y hy) = f y

/-- Actual holomorphic local representatives are smooth, by the proved
finite-dimensional Cauchy power-series theorem. -/
theorem hasSmoothLiftAt_of_hasHolomorphicLiftAt [FiniteDimensional ℂ V]
    [CompleteSpace E] {f : V → Projectivization ℂ E} {x : V}
    (h : ProjectiveHolomorphic.HasHolomorphicLiftAt f x) : HasSmoothLiftAt f x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := h
  have ha := FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hF
  have hs : ContDiffOn ℂ ∞ F U := ha.contDiffOn_of_completeSpace
  exact ⟨U, hU, hx, F, hs.restrict_scalars ℝ, h0, hrep⟩

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The literal normalized outer-product formula is smooth wherever
its homogeneous vector is smooth and nonzero. -/
theorem contDiffAt_vectorProjection_apply {F : V → E} {x : V}
    {r : WithTop ℕ∞} (hF : ContDiffAt ℝ r F x) (h0 : F x ≠ 0) (e : E) :
    ContDiffAt ℝ r (fun y => vectorProjection (F y) e) x := by
  have hnorm : ContDiffAt ℝ r (fun y => ((‖F y‖ ^ 2 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hF.norm_sq ℂ)
  have hden : ((‖F x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hnum : ContDiffAt ℝ r (fun y => @inner ℂ E _ (F y) e) x :=
    hF.inner ℂ contDiffAt_const
  have hquot : ContDiffAt ℝ r
      (fun y => @inner ℂ E _ (F y) e / ((‖F y‖ ^ 2 : ℝ) : ℂ)) x :=
    by simpa only [div_eq_mul_inv] using hnum.mul (hnorm.inv hden)
  have hsmul : ContDiff ℝ r (fun p : ℂ × E => p.1 • p.2) :=
    (contDiff_smul (𝕜 := ℂ)).restrict_scalars ℝ
  simpa only [vectorProjection_apply] using
    hsmul.contDiffAt.comp x (hquot.prodMk hF)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- Intrinsic projected sections inherit smoothness from genuine local frames. -/
theorem contDiffAt_lineProjection_apply {f : V → Projectivization ℂ E} {x : V}
    (h : HasSmoothLiftAt f x) (e : E) :
    ContDiffAt ℝ ∞ (fun y => lineProjection (f y) e) x := by
  obtain ⟨U, hU, hx, F, hF, h0, hrep⟩ := h
  have heq : (fun y => lineProjection (f y) e) =ᶠ[𝓝 x]
      (fun y => vectorProjection (F y) e) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← hrep y hy, lineProjection_mk]
  exact (contDiffAt_vectorProjection_apply (hF.contDiffAt (hU.mem_nhds hx))
    (h0 x hx) e).congr_of_eventuallyEq heq

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- For a finite-dimensional target, all projected sections determine
the smoothness of the actual operator-valued projector. -/
theorem contDiff_realLineProjection [FiniteDimensional ℂ E]
    {f : V → Projectivization ℂ E} (h : ∀ x, HasSmoothLiftAt f x) :
    ContDiff ℝ ∞ (fun x => (lineProjection (f x)).restrictScalars ℝ) := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  apply contDiff_clm_apply_iff.mpr
  intro e
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact contDiffAt_lineProjection_apply (h x) e

/-- A contractive projective map with actual smooth local representatives
has a constructed smooth nonzero homogeneous lift on an open neighborhood
of every prescribed closed Euclidean ball. -/
theorem exists_smooth_lift_on_closedBall [FiniteDimensional ℂ E]
    {f : V → Projectivization ℂ E}
    (hsmooth : ∀ x, HasSmoothLiftAt f x)
    (hcontract : ∀ x, HasContractiveMetricAt f x) (B : ℝ) :
    ∃ U : Set V, IsOpen U ∧ closedBall (0 : V) B ⊆ U ∧
      ∃ S : V → E, ContDiff ℝ ∞ S ∧
        ∃ h0 : ∀ x ∈ U, S x ≠ 0,
          ∀ x (hx : x ∈ U), Projectivization.mk ℂ (S x) (h0 x hx) = f x := by
  let P : V → E →L[ℝ] E := fun x => (lineProjection (f x)).restrictScalars ℝ
  let K : ℝ≥0 := ⟨2 * Real.sqrt Real.pi, by positivity⟩
  have hP : ContDiff ℝ ∞ P := contDiff_realLineProjection hsmooth
  have hLip : LipschitzWith K P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdiff : P x - P y =
        (lineProjection (f x) - lineProjection (f y)).restrictScalars ℝ := rfl
    rw [dist_eq_norm, hdiff, ContinuousLinearMap.norm_restrictScalars, dist_eq_norm]
    exact norm_lineProjection_sub_le hcontract y x
  have hid : ∀ x v, P x (P x v) = P x v := by
    intro x v
    exact (lineProjection_apply_eq_self_iff (f x) _).mpr
      (lineProjection_apply_mem (f x) v)
  let v₀ := (f 0).rep
  have hv₀ : v₀ ≠ 0 := (f 0).rep_nonzero
  have hbase : P 0 v₀ = v₀ := by
    apply (lineProjection_apply_eq_self_iff (f 0) v₀).mpr
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (by simp [v₀])
  obtain ⟨S, hS, hfix, hnonzero⟩ := exists_smooth_fixed_frame hP hLip hid hv₀ hbase B
  let U : Set V := {x | S x ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage hS.continuous
  have h0 : ∀ x ∈ U, S x ≠ 0 := fun _ hx => hx
  refine ⟨U, hU, ?_, S, hS, h0, ?_⟩
  · intro x hx
    exact hnonzero x (by simpa only [mem_closedBall, dist_zero_right] using hx)
  · intro x hx
    have heq : lineProjection (f x) (S x) = S x := hfix x
    have hp := projectivization_lineProjection (f x) (S x)
      (show lineProjection (f x) (S x) ≠ 0 by rw [heq]; exact h0 x hx)
    simpa only [heq] using hp

/-- The smooth frame construction starts from the original local
holomorphic definition and the actual contractive metric bound. -/
theorem exists_smooth_lift_on_closedBall_of_contracting
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    {f : V → Projectivization ℂ E}
    (hcontract : ∀ x, HasContractiveMetricAt f x) (B : ℝ) :
    ∃ U : Set V, IsOpen U ∧ closedBall (0 : V) B ⊆ U ∧
      ∃ S : V → E, ContDiff ℝ ∞ S ∧
        ∃ h0 : ∀ x ∈ U, S x ≠ 0,
          ∀ x (hx : x ∈ U), Projectivization.mk ℂ (S x) (h0 x hx) = f x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact exists_smooth_lift_on_closedBall
    (fun x => hasSmoothLiftAt_of_hasHolomorphicLiftAt
      (hcontract x).hasHolomorphicLiftAt) hcontract B

end
end SedenionicHopf.GlobalProjectiveFrame
