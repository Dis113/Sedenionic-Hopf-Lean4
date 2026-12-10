import SedenionicHopf.PolynomialMeanBound
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.NormedSpace.Multilinear.Curry

/-!
# Uniform integral bounds for actual finite Taylor sums

For every fixed order, actual finite sums of continuous multilinear
forms constitute a finite-dimensional subspace of continuous functions.
Consequently their point evaluations are controlled by an actual L¹
integral, with a constant chosen before the Taylor coefficients and any
scalar dilation of the input. This is the fixed-order ingredient in
mean-to-pointwise interpolation.
-/

namespace SedenionicHopf.AnalyticTaylorBound

open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem multilinear_finiteDimensional (j : ℕ) :
    FiniteDimensional ℝ (E [×j]→L[ℝ] ℝ) := by
  induction j with
  | zero =>
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryFin0 ℝ E ℝ).toLinearEquiv.toLinearMap
        (continuousMultilinearCurryFin0 ℝ E ℝ).injective
  | succ j ih =>
      letI := ih
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).toLinearEquiv.toLinearMap
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).injective

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Evaluation of the first `k` actual multilinear coefficients on the
diagonal of a continuous coordinate map. -/
def finiteTaylorMap (coordinates : C(K, E)) (k : ℕ) :
    (∀ j : Fin k, E [×j.val]→L[ℝ] ℝ) →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => ∑ j : Fin k, p j (fun _ => coordinates x), by
    apply continuous_finset_sum
    intro j _
    exact (p j).cont.comp (continuous_pi fun _ => coordinates.continuous)⟩
  map_add' p q := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c p := by ext x; simp [Finset.mul_sum]

/-- The constant controlling actual Taylor partial sums is independent
of all coefficients in the formal multilinear series. -/
theorem exists_partialSum_integral_bound (coordinates : C(K, E)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : FormalMultilinearSeries ℝ E ℝ, ∀ x : K,
      ‖p.partialSum k (coordinates x)‖ ≤
        C * ∫ y, ‖p.partialSum k (coordinates y)‖ ∂μ := by
  letI : ∀ j : Fin k, FiniteDimensional ℝ (E [×j.val]→L[ℝ] ℝ) :=
    fun j => multilinear_finiteDimensional j.val
  let L := finiteTaylorMap coordinates k
  obtain ⟨C, hC, hbound⟩ := PolynomialMeanBound.exists_integral_bound μ (LinearMap.range L)
  refine ⟨C, hC, ?_⟩
  intro p x
  let q : ∀ j : Fin k, E [×j.val]→L[ℝ] ℝ := fun j => p j.val
  have h := hbound (L q) ⟨q, rfl⟩ x
  have heval (y : K) : (L q) y = p.partialSum k (coordinates y) := by
    exact Fin.sum_univ_eq_sum_range
      (fun j => (p j) (fun _ => coordinates y)) k
  simpa only [heval] using h

/-- The same fixed constant works after every real scalar dilation.
The dilation is incorporated into actual multilinear coefficients. -/
theorem exists_scaled_partialSum_integral_bound (coordinates : C(K, E)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : FormalMultilinearSeries ℝ E ℝ, ∀ r : ℝ, ∀ x : K,
      ‖p.partialSum k (r • coordinates x)‖ ≤
        C * ∫ y, ‖p.partialSum k (r • coordinates y)‖ ∂μ := by
  obtain ⟨C, hC, hbound⟩ := exists_partialSum_integral_bound μ coordinates k
  refine ⟨C, hC, ?_⟩
  intro p r x
  let q : FormalMultilinearSeries ℝ E ℝ := fun j =>
    (p j).compContinuousLinearMap (fun _ => r • ContinuousLinearMap.id ℝ E)
  have hq : ∀ v : E, q.partialSum k v = p.partialSum k (r • v) := by
    intro v
    simp [q, FormalMultilinearSeries.partialSum,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simpa only [hq] using hbound q x

omit [FiniteDimensional ℝ E] in
/-- The value at zero of an actual nonempty Taylor partial sum is its
zeroth coefficient. -/
theorem partialSum_zero (p : FormalMultilinearSeries ℝ E ℝ) {k : ℕ} (hk : 0 < k) :
    p.partialSum k 0 = (p 0) (fun _ => 0) := by
  unfold FormalMultilinearSeries.partialSum
  apply Finset.sum_eq_single 0
  · intro j _ hj
    exact (p j).map_coord_zero ⟨0, Nat.pos_of_ne_zero hj⟩ rfl
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hk))

/-- A fixed-order Taylor remainder and an actual nonnegative integral
control the center value. The constant is chosen before the analytic
function, the expansion, the center, and the dilation radius.

The remainder bound is an input to this interpolation lemma; it must
be derived from the uniform analytic estimates in its application. -/
theorem exists_mean_remainder_bound (coordinates : C(K, E))
    (zeroPoint : K) (hzero : coordinates zeroPoint = 0) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : E → ℝ) (p : FormalMultilinearSeries ℝ E ℝ) (x : E),
        HasFPowerSeriesAt f p x → ∀ r A : ℝ,
        Integrable (fun y => f (x + r • coordinates y)) μ →
        (∀ y : K, 0 ≤ f (x + r • coordinates y)) →
        (∀ y : K,
          ‖f (x + r • coordinates y) - p.partialSum k (r • coordinates y)‖ ≤ A * r ^ k) →
        f x ≤ C * ((∫ y, f (x + r • coordinates y) ∂μ) + μ.real Set.univ * (A * r ^ k)) := by
  obtain ⟨C, hC, hbound⟩ := exists_scaled_partialSum_integral_bound μ coordinates k
  refine ⟨C, hC, ?_⟩
  intro f p x hp r A hfint hnonneg herror
  have hcenter : p.partialSum k (r • coordinates zeroPoint) = f x := by
    rw [hzero, smul_zero, partialSum_zero p hk, hp.coeff_zero]
  have hpoint (y : K) :
      ‖p.partialSum k (r • coordinates y)‖ ≤ f (x + r • coordinates y) + A * r ^ k := by
    have htriangle := norm_add_le
      (p.partialSum k (r • coordinates y) - f (x + r • coordinates y))
      (f (x + r • coordinates y))
    rw [sub_add_cancel, Real.norm_of_nonneg (hnonneg y)] at htriangle
    have herr : ‖p.partialSum k (r • coordinates y) - f (x + r • coordinates y)‖ ≤ A * r ^ k := by
      simpa only [norm_sub_rev] using herror y
    linarith
  have hint : (∫ y, ‖p.partialSum k (r • coordinates y)‖ ∂μ) ≤
      (∫ y, f (x + r • coordinates y) ∂μ) + μ.real Set.univ * (A * r ^ k) := by
    calc
      _ ≤ ∫ y, f (x + r • coordinates y) + A * r ^ k ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hfint.add (integrable_const _)) (Filter.Eventually.of_forall hpoint)
      _ = _ := by rw [integral_add hfint (integrable_const _), integral_const]; rfl
  calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ = ‖p.partialSum k (r • coordinates zeroPoint)‖ := congrArg norm hcenter.symm
    _ ≤ C * ∫ y, ‖p.partialSum k (r • coordinates y)‖ ∂μ := hbound p r zeroPoint
    _ ≤ C * ((∫ y, f (x + r • coordinates y) ∂μ) + μ.real Set.univ * (A * r ^ k)) :=
      mul_le_mul_of_nonneg_left hint hC.le

omit [FiniteDimensional ℝ E] in
/-- A literal geometric coefficient bound on an actual convergent
multilinear power series gives an explicit fixed-order remainder.
Uniformity of `M` and `T` therefore gives uniformity of the remainder
constant `2 * M * T^k`. -/
theorem norm_sub_partialSum_le_of_coeff_bound
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ} {x h : E} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x ρ) (hh : h ∈ EMetric.ball (0 : E) ρ)
    {M T r : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hr : ‖h‖ ≤ r)
    (hsmall : T * r ≤ 1 / 2) (hcoeff : ∀ j : ℕ, ‖p j‖ ≤ M * T ^ j) (k : ℕ) :
    ‖f (x + h) - p.partialSum k h‖ ≤ (2 * M * T ^ k) * r ^ k := by
  have hr0 : 0 ≤ r := (norm_nonneg h).trans hr
  have hq0 : 0 ≤ T * r := mul_nonneg hT hr0
  have hq1 : T * r < 1 := by linarith
  have hterm (j : ℕ) : ‖(p j) (fun _ => h)‖ ≤ M * (T * r) ^ j := by
    calc
      _ ≤ ‖p j‖ * ∏ _i : Fin j, ‖h‖ := (p j).le_opNorm _
      _ = ‖p j‖ * ‖h‖ ^ j := by simp
      _ ≤ (M * T ^ j) * r ^ j := by gcongr; exact hcoeff j
      _ = M * (T * r) ^ j := by rw [mul_pow]; ring
  have htail := norm_sub_le_of_geometric_bound_of_hasSum hq1 hterm (hp.hasSum hh) k
  have hA : 0 ≤ M * (T * r) ^ k := mul_nonneg hM (pow_nonneg hq0 k)
  have hdenom : 0 < 1 - T * r := sub_pos.mpr hq1
  have hdiv : M * (T * r) ^ k / (1 - T * r) ≤ 2 * (M * (T * r) ^ k) := by
    apply (div_le_iff₀ hdenom).mpr
    nlinarith [mul_nonneg hA (show 0 ≤ 1 - 2 * (T * r) by linarith)]
  calc
    _ = ‖p.partialSum k h - f (x + h)‖ := norm_sub_rev _ _
    _ ≤ M * (T * r) ^ k / (1 - T * r) := htail
    _ ≤ 2 * (M * (T * r) ^ k) := hdiv
    _ = (2 * M * T ^ k) * r ^ k := by rw [mul_pow]; ring

end

end SedenionicHopf.AnalyticTaylorBound
