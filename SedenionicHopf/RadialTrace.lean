import SedenionicHopf.PeriodicPotential
import SedenionicHopf.ComplexStructure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for the local monotonicity formula

The weight vanishes quadratically on the unit sphere. Extending the
weighted directional derivative by zero therefore preserves its line
derivative at every boundary point. Integration by parts on the whole
space gives the desired identity without requiring a global potential.
-/

namespace SedenionicHopf.RadialTrace

open MeasureTheory Metric Set Filter EuclideanWirtinger
open scoped Topology InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

/-- Both the function and its derivative vanish on the unit sphere. The
extension by zero is therefore differentiable along the same lines. -/
private theorem extension {g g' : Source n → ℝ} {u : Source n}
    (hd : ∀ x ∈ closedBall (0 : Source n) 1, HasLineDerivAt ℝ g (g' x) x u)
    (hb : ∀ x, ‖x‖ = 1 → g x = 0 ∧ g' x = 0) (x : Source n) :
    HasLineDerivAt ℝ ((closedBall 0 1).indicator g) ((closedBall 0 1).indicator g' x) x u := by
  have ht : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • u) by fun_prop).tendsto 0
  rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
  · have hm : x ∈ ball (0 : Source n) 1 := mem_ball_zero_iff.mpr hx
    rw [indicator_of_mem (ball_subset_closedBall hm)]
    apply HasDerivAt.congr_of_eventuallyEq (hd x (ball_subset_closedBall hm))
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hm)] with t h
    exact indicator_of_mem (ball_subset_closedBall h) g
  · have hm : x ∈ closedBall (0 : Source n) 1 := by simpa [mem_closedBall] using hx.le
    have hd' := hasLineDerivAt_iff_isLittleO_nhds_zero.mp (hd x hm)
    rw [hasLineDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hd'.bound hc] with t h
    rw [indicator_of_mem hm, indicator_of_mem hm]
    by_cases ht' : x + t • u ∈ closedBall (0 : Source n) 1
    · rwa [indicator_of_mem ht']
    · rw [indicator_of_not_mem ht', (hb x hx).1, (hb x hx).2]
      simp only [smul_zero, sub_zero, norm_zero]
      positivity
  · have hm : x ∉ closedBall (0 : Source n) 1 := by simpa [mem_closedBall] using hx
    rw [indicator_of_not_mem hm]
    apply HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    filter_upwards [ht.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hm)] with t h
    exact indicator_of_not_mem h g

/-- Integrate the derivative of the zero extension against the constant one. -/
private theorem integral_zero {g g' : Source n → ℝ} {u : Source n}
    (hg : ContinuousOn g (closedBall 0 1)) (hg' : ContinuousOn g' (closedBall 0 1))
    (hd : ∀ x ∈ closedBall (0 : Source n) 1, HasLineDerivAt ℝ g (g' x) x u)
    (hb : ∀ x, ‖x‖ = 1 → g x = 0 ∧ g' x = 0) :
    (∫ x in closedBall (0 : Source n) 1, g' x) = 0 := by
  let S := closedBall (0 : Source n) 1
  have hi : Integrable (S.indicator g) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hg.integrableOn_compact (isCompact_closedBall _ _))
  have hi' : Integrable (S.indicator g') volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hg'.integrableOn_compact (isCompact_closedBall _ _))
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (f := fun _ => 1) (f' := fun _ => 0) (g := S.indicator g) (g' := S.indicator g')
    (v := u) (by simp)
    (by simpa using hi') (by simpa using hi)
    (fun _ => hasDerivAt_const (0 : ℝ) (1 : ℝ)) (extension hd hb)
  simpa [S, integral_indicator measurableSet_closedBall] using he

/-- Recover the radial differential from the real and imaginary coordinates. -/
private theorem resolve (y : Source n) (L : Source n →L[ℝ] ℝ) :
    let e : Fin n → Source n := fun j => EuclideanSpace.single j 1
    (∑ j : Fin n, (⟪y, e j⟫_ℝ * L (e j) +
      ⟪y, Complex.I • e j⟫_ℝ * L (Complex.I • e j))) = L y := by
  intro e
  have eq (j : Fin n) : y j • e j =
      ⟪y, e j⟫_ℝ • e j + ⟪y, Complex.I • e j⟫_ℝ • (Complex.I • e j) := by
    have he : (ComplexStructure.canonical n).hermitian y (e j) = y j := by
      rw [ComplexStructure.hermitian_eq_sum]
      simp [e, EuclideanSpace.single_apply]
    rw [← ComplexStructure.canonical_J_apply, ← ComplexStructure.hermitian_im,
      ← ComplexStructure.hermitian_re, he]
    rw [ComplexStructure.canonical_J_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul, ← add_smul, Complex.re_add_im]
  have hy : y = ∑ k : Fin n, y k • e k := by
    ext k
    change y k = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n => ℂ) k)
      (∑ l : Fin n, y l • e l)
    rw [map_sum]
    simp [e, PiLp.projₗ, EuclideanSpace.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp only [eq, map_add, map_smul, smul_eq_mul]

/-- Integrate one coordinate derivative against the squared radial weight. -/
private theorem weighted_ibp {g g' : Source n → ℝ} {u : Source n}
    (hg : ContinuousOn g (closedBall 0 1)) (hg' : ContinuousOn g' (closedBall 0 1))
    (hd : ∀ x ∈ closedBall (0 : Source n) 1, HasLineDerivAt ℝ g (g' x) x u) :
    (∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2 * g' y) =
      4 * (∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) * (⟪y, u⟫_ℝ * g y)) := by
  let w := fun y : Source n => 1 - ‖y‖ ^ 2
  have hw : ContinuousOn w (closedBall 0 1) := by unfold w; fun_prop
  have hL := (hw.pow 2).mul hg'
  have hinner : ContinuousOn (fun y => ⟪y, u⟫_ℝ) (closedBall 0 1) := by fun_prop
  have hR := hw.mul (hinner.mul hg)
  have he := integral_zero (u := u) ((hw.pow 2).mul hg)
    (hL.sub ((continuousOn_const (c := (4 : ℝ))).mul hR))
  have hd' (y : Source n) (hy : y ∈ closedBall (0 : Source n) 1) :
      HasLineDerivAt ℝ (fun x => w x ^ 2 * g x)
        (w y ^ 2 * g' y - 4 * (w y * (⟪y, u⟫_ℝ * g y))) y u := by
    have hdv : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hdw : HasDerivAt (fun t : ℝ => w (y + t • u)) (-(2 * ⟪y, u⟫_ℝ)) 0 := by
      simpa [w] using hdv.norm_sq.const_sub 1
    have hg0 := hd y hy
    unfold HasLineDerivAt at hg0 ⊢
    convert ((hdw.pow 2).mul hg0) using 1
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  specialize he hd' (by intro x hx; simp [w, hx])
  rw [integral_sub (hL.integrableOn_compact (isCompact_closedBall _ _))
    ((hR.integrableOn_compact (isCompact_closedBall _ _)).const_mul _),
    integral_const_mul, sub_eq_zero] at he
  exact he

/-- Weighted radial integration by parts on the closed unit ball. The two
real coordinate directions of each complex line contribute its line trace.
The squared weight and its first derivative vanish on the boundary. -/
theorem trace_integral [NeZero n] {v : Source n → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball (0 : Source n) 1.5)) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 * (∫ y in closedBall (0 : Source n) 1, (1 - ‖y‖ ^ 2) ^ 2 *
      (∑ j : Fin n, PeriodicPotential.lineTrace v (EuclideanSpace.single j 1) (t • y))) =
    4 * (∫ y in closedBall (0 : Source n) 1,
      (1 - ‖y‖ ^ 2) * (t * fderiv ℝ v (t • y) y)) := by
  let S := closedBall (0 : Source n) 1
  let e : Fin n → Source n := fun j => EuclideanSpace.single j 1
  let D (u y : Source n) := t * fderiv ℝ v (t • y) u
  let H (u y : Source n) := t ^ 2 * fderiv ℝ (fderiv ℝ v) (t • y) u u
  let w (y : Source n) := 1 - ‖y‖ ^ 2
  let L (u y : Source n) := w y ^ 2 * H u y
  let R (u y : Source n) := w y * (⟪y, u⟫_ℝ * D u y)
  have hm : MapsTo (fun y : Source n => t • y) S (ball (0 : Source n) 1.5) := by
    intro y hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    have hy' : ‖y‖ ≤ 1 := by simpa [S, mem_closedBall] using hy
    exact (mul_le_one₀ ht1 (norm_nonneg _) hy').trans_lt (by norm_num)
  have h1 := hv.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have h2 := h1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hs : ContinuousOn (fun y : Source n => t • y) S := by fun_prop
  have hcD (u) : ContinuousOn (D u) S :=
    continuousOn_const.mul ((h1.continuousOn.comp hs hm).clm_apply continuousOn_const)
  have hcH (u) : ContinuousOn (H u) S := continuousOn_const.mul
    (((h2.comp hs hm).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hd (u : Source n) (y : Source n) (hy : y ∈ S) :
      HasLineDerivAt ℝ (D u) (H u y) y u := by
    have htv := (h1.contDiffAt (isOpen_ball.mem_nhds (hm hy))).differentiableAt le_rfl
    have hA := (htv.hasFDerivAt.clm_apply (hasFDerivAt_const u (t • y))).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t)
    simpa [D, H, Function.comp_def, sq, mul_assoc] using (hA.const_mul t).hasLineDerivAt u
  have hiL (u) : IntegrableOn (L u) S volume :=
    ((show ContinuousOn (fun y => w y ^ 2) S by unfold w; fun_prop).mul (hcH u)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hiR (u) : IntegrableOn (R u) S volume :=
    ((show ContinuousOn w S by unfold w; fun_prop).mul
      ((show ContinuousOn (fun y => ⟪y, u⟫_ℝ) S by fun_prop).mul (hcD u))).integrableOn_compact
        (isCompact_closedBall _ _)
  have hpart (u) : (∫ y in S, L u y) = 4 * (∫ y in S, R u y) :=
    weighted_ibp (hcD u) (hcH u) (hd u)
  have he : (∫ y in S, ∑ j, (L (e j) y + L (Complex.I • e j) y)) =
      4 * (∫ y in S, ∑ j, (R (e j) y + R (Complex.I • e j) y)) := by
    rw [integral_finset_sum (f := fun j y => L (e j) y + L (Complex.I • e j) y)
        _ (fun j _ => (hiL (e j)).add (hiL (Complex.I • e j))),
      integral_finset_sum (f := fun j y => R (e j) y + R (Complex.I • e j) y)
        _ (fun j _ => (hiR (e j)).add (hiR (Complex.I • e j))),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (hiL _) (hiL _), integral_add (hiR _) (hiR _), hpart, hpart, mul_add]
  have hleft (y : Source n) : (∑ j, (L (e j) y + L (Complex.I • e j) y)) =
      t ^ 2 * (w y ^ 2 * ∑ j, PeriodicPotential.lineTrace v (e j) (t • y)) := by
    simp only [L, H, PeriodicPotential.lineTrace, ← mul_add, ← Finset.mul_sum]
    ring
  have hright (y : Source n) : (∑ j, (R (e j) y + R (Complex.I • e j) y)) =
      w y * (t * fderiv ℝ v (t • y) y) := by
    have h := resolve y (t • fderiv ℝ v (t • y))
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at h
    simp only [R, D, ← mul_add, ← Finset.mul_sum]
    exact congrArg (fun z => w y * z) h
  simp_rw [hleft, hright] at he
  rw [integral_const_mul] at he
  exact he

end
end SedenionicHopf.RadialTrace
