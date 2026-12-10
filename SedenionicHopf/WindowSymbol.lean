import SedenionicHopf.MetricDiscrepancy
import SedenionicHopf.Chapter20MeanDeficit
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier commutator for the local mixed Hessian

Each integration by parts differentiates a compactly supported product,
so the potential only needs to be smooth on the input ball. The bounds
use the unnormalized mixed Hessian and the Fourier convention in cycles
per unit length.
-/

namespace SedenionicHopf.WindowSymbol

open MeasureTheory EuclideanWirtinger MixedComplexHessian Filter Metric Complex
open scoped Real FourierTransform ContDiff Topology ComplexConjugate RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {T : ℝ} {U v : Source n → ℝ}

/-- An orthonormal complex coordinate direction. -/
def e (j : Fin n) : Source n := EuclideanSpace.single j 1

/-- An entry of the windowed mixed Hessian before division by π. -/
def entry (U v : Source n → ℝ) (j k : Fin n) (x : Source n) : ℂ :=
  (U x : ℂ) * mixedHessian v x (e j) (e k)

private def D (u : Source n) (f : Source n → ℝ) (x : Source n) : ℝ :=
  fderiv ℝ f x u

private theorem deriv_window (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T) (u : Source n) :
    ContDiff ℝ ∞ (D u U) ∧ HasCompactSupport (D u U) ∧
      tsupport (D u U) ⊆ ball (0 : Source n) T := by
  have h : tsupport (D u U) ⊆ tsupport U := by
    apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [D, hzero])
  exact ⟨(hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) h,h.trans hs⟩

private theorem deriv_local (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T))
    (u : Source n) : ContDiffOn ℝ ∞ (D u v) (ball (0 : Source n) T) := by
  intro x hx
  have h := (hv.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply (contDiffAt_const (c := u))).contDiffWithinAt

private theorem multiply {f : Source n → ℂ}
    (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : Source n) T)) :
    ContDiff ℝ ∞ (fun x => (U x : ℂ) * f x) ∧
      HasCompactSupport (fun x => (U x : ℂ) * f x) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport U
    · exact (ofRealCLM.contDiff.comp hU).contDiffAt.mul
        (hf.contDiffAt (isOpen_ball.mem_nhds (hs hx)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [show U y = 0 from hy]
  · apply HasCompactSupport.intro hc
    intro x hx
    simp [show U x = 0 from (not_mem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

theorem product_regular (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) :
    ContDiff ℝ ∞ (fun x => (↑(U x * v x) : ℂ)) ∧
      HasCompactSupport (fun x => (↑(U x * v x) : ℂ)) := by
  simp only [ofReal_mul]
  exact multiply (f := fun y => (v y : ℂ)) hU hc hs (ofRealCLM.contDiff.comp_contDiffOn hv)

theorem entry_regular (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (j k : Fin n) :
    ContDiff ℝ ∞ (entry U v j k) ∧ HasCompactSupport (entry U v j k) := by
  apply multiply (f := fun x => mixedHessian v x (e j) (e k)) hU hc hs
  intro x hx
  have h := ((hv.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := ∞)
    (by simp)).fderiv_right (m := ∞) (by simp)
  have h' (u w : Source n) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ v) y u w) x :=
    (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold mixedHessian
  apply ContDiffAt.contDiffWithinAt
  exact ((ofRealCLM.contDiff.contDiffAt.comp x ((h' _ _).add (h' _ _))).add
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x
      ((h' _ _).sub (h' _ _))))).div_const _

private theorem int_prod (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) :
    Integrable (fun x => (↑(U x * v x) : ℂ)) := by
  obtain ⟨h,h'⟩ := product_regular hU hc hs hv
  exact h.continuous.integrable_of_hasCompactSupport h'

private theorem transform_add {f g : Source n → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : Source n) : 𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourierIntegral_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg)

private theorem transform_mul (f : Source n → ℂ) (c : ℂ) (ξ : Source n) :
    𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourierIntegral_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

private def m (u ξ : Source n) : ℂ := 2 * π * I * (⟪ξ,u⟫ : ℝ)

private theorem transform_deriv {f : Source n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u ξ : Source n) :
    𝓕 (fun x => fderiv ℝ f x u) ξ = m u ξ * 𝓕 f ξ := by
  have hi : Integrable (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv ℝ)
  rw [← Real.fourierIntegral_continuousLinearMap_apply hi,
    Real.fourierIntegral_fderiv (hf.continuous.integrable_of_hasCompactSupport hc)
      (hf.differentiable (by simp)) hi, VectorFourier.fourierSMulRight_apply]
  simp only [ContinuousLinearMap.neg_apply, show (innerSL ℝ) ξ u = ⟪ξ,u⟫ by rfl, real_smul, smul_eq_mul,
    ofReal_neg, m]
  ring

private def hat (U v : Source n → ℝ) (ξ : Source n) : ℂ :=
  𝓕 (fun x => (↑(U x * v x) : ℂ)) ξ

private theorem first (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (u ξ : Source n) :
    hat U (D u v) ξ = m u ξ * hat U v ξ - hat (D u U) v ξ := by
  obtain ⟨hh,hc'⟩ := product_regular hU hc hs hv
  obtain ⟨hu,hc'',hs'⟩ := deriv_window hU hc hs u
  rw [eq_sub_iff_add_eq]
  unfold hat
  rw [← transform_add (int_prod hU hc hs (deriv_local hv u)) (int_prod hu hc'' hs' hv),
    ← transform_deriv hh hc' u]
  congr 1
  funext x
  by_cases hx : x ∈ tsupport U
  · have hx' := (hv.contDiffAt (isOpen_ball.mem_nhds (hs hx))).differentiableAt (by simp)
    have hdx := hU.differentiable (by simp) x
    rw [show (fun y => (↑(U y * v y) : ℂ)) =
        ofRealCLM ∘ (fun y => U y * v y) from rfl,
      fderiv_comp x ofRealCLM.differentiableAt (hdx.mul hx'),
      fderiv_mul hdx hx', ContinuousLinearMap.fderiv]
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_add, ofReal_mul]
    ring
  · have hz : U =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hx
    have hf : (fun y => (↑(U y * v y) : ℂ)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hz] with y hy
      simp [show U y = 0 from hy]
    rw [hf.fderiv_eq]
    simp [D, show U x = 0 from hz.eq_of_nhds, fderiv_of_not_mem_tsupport ℝ hx]

private theorem twice (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (u w ξ : Source n) :
    hat U (D u (D w v)) ξ = m u ξ * (m w ξ * hat U v ξ - hat (D w U) v ξ) -
      (m w ξ * hat (D u U) v ξ - hat (D w (D u U)) v ξ) := by
  obtain ⟨hu,hc',hs'⟩ := deriv_window hU hc hs u
  rw [first hU hc hs (deriv_local hv w), first hU hc hs hv, first hu hc' hs' hv]

private theorem second_eq (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (u w x : Source n) :
    U x * D u (D w v) x = U x * fderiv ℝ (fderiv ℝ v) x u w := by
  by_cases hx : x ∈ tsupport U
  · have hx' := ((hv.contDiffAt (isOpen_ball.mem_nhds (hs hx))).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
    unfold D
    rw [fderiv_clm_apply hx' (differentiableAt_const w)]
    simp
  · rw [show U x = 0 from (not_mem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds,
      zero_mul, zero_mul]

private def mix (a b c d : ℂ) : ℂ := (1 / 4 : ℂ) * ((a + b) + I * (c + (-1) * d))

private theorem transform_mix {a b c d : Source n → ℂ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d)
    (ξ : Source n) :
    𝓕 (fun y => mix (a y) (b y) (c y) (d y)) ξ =
      mix (𝓕 a ξ) (𝓕 b ξ) (𝓕 c ξ) (𝓕 d ξ) := by
  unfold mix
  rw [transform_mul, transform_add (ha.add hb : Integrable (fun y => a y + b y))
      ((hc.add (hd.const_mul (-1))).const_mul I :
        Integrable (fun y => I * (c y + (-1) * d y))),
    transform_add ha hb, transform_mul, transform_add hc (hd.const_mul (-1)), transform_mul]

private theorem transform_entry (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (j k : Fin n) (ξ : Source n) :
    𝓕 (entry U v j k) ξ =
      mix (hat U (D (e j) (D (e k) v)) ξ) (hat U (D (I • e j) (D (I • e k) v)) ξ)
        (hat U (D (I • e j) (D (e k) v)) ξ) (hat U (D (e j) (D (I • e k) v)) ξ) := by
  have h (u w : Source n) := int_prod hU hc hs (deriv_local (deriv_local hv w) u)
  unfold hat
  rw [← transform_mix (h (e j) (e k)) (h (I • e j) (I • e k))
    (h (I • e j) (e k)) (h (e j) (I • e k))]
  congr 1
  funext x
  simp only [entry, mixedHessian, mix, second_eq hs hv, ofReal_add, ofReal_sub, ofReal_mul]
  ring

private def lead (U v : Source n → ℝ) (ξ u w : Source n) : ℂ :=
  m u ξ * m w ξ * hat U v ξ

private theorem symbol (U v : Source n → ℝ) (j k : Fin n) (ξ : Source n) :
    mix (lead U v ξ (e j) (e k)) (lead U v ξ (I • e j) (I • e k))
      (lead U v ξ (I • e j) (e k)) (lead U v ξ (e j) (I • e k)) =
        -(π : ℂ) ^ 2 * ξ j * conj (ξ k) * hat U v ξ := by
  have inner_eq (y : Source n) : ⟪ξ,y⟫ = RCLike.re (inner (𝕜 := ℂ) ξ y) := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h₁ (i : Fin n) : ⟪ξ,e i⟫ = (ξ i).re := by
    rw [inner_eq, e, EuclideanSpace.inner_single_right]
    simp
  have h₂ (i : Fin n) : ⟪ξ,I • e i⟫ = (ξ i).im := by
    rw [inner_eq, inner_smul_right, e, EuclideanSpace.inner_single_right]
    simp
  have h (z : ℂ) : (z.re : ℂ) + I * z.im = z := by rw [mul_comm I, re_add_im]
  have h' (z : ℂ) : (z.re : ℂ) - I * z.im = conj z := by
    simpa [sub_eq_add_neg] using h (conj z)
  simp only [mix, lead, m, h₁, h₂]
  conv_rhs => rw [← h' (ξ k), ← h (ξ j)]
  ring_nf
  simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
  ring

private theorem mix_le {a b c d : ℂ} {C : ℝ}
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C) :
    ‖mix a b c d‖ ≤ C := by
  have h1 : ‖a + b‖ ≤ C + C := (norm_add_le _ _).trans (add_le_add ha hb)
  have h2 : ‖I * (c + (-1) * d)‖ ≤ C + C := by
    rw [norm_mul, norm_I, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact (norm_sub_le _ _).trans (add_le_add hc hd)
  unfold mix
  rw [norm_mul]
  have h : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h]
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

private theorem diff_mix {a b c d a' b' c' d' : ℂ} {C : ℝ}
    (ha : ‖a - a'‖ ≤ C) (hb : ‖b - b'‖ ≤ C) (hc : ‖c - c'‖ ≤ C) (hd : ‖d - d'‖ ≤ C) :
    ‖mix a b c d - mix a' b' c' d'‖ ≤ C := by
  rw [show mix a b c d - mix a' b' c' d' = mix (a - a') (b - b') (c - c') (d - d')
    by unfold mix; ring]
  exact mix_le ha hb hc hd

private theorem norm_m {u : Source n} (hu : ‖u‖ = 1) (ξ : Source n) :
    ‖m u ξ‖ ≤ 2 * π * ‖ξ‖ := by
  rw [m, norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [hu] using (norm_inner_le_norm (𝕜 := ℝ) ξ u)

private theorem diff_le (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (u w ξ : Source n) {A B : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (ha : ‖hat (D w U) v ξ‖ ≤ A) (ha' : ‖hat (D u U) v ξ‖ ≤ A)
    (hb : ‖hat (D w (D u U)) v ξ‖ ≤ B) :
    ‖lead U v ξ u w - hat U (D u (D w v)) ξ‖ ≤ 4 * π * ‖ξ‖ * A + B := by
  have h1 : ‖m u ξ * hat (D w U) v ξ‖ ≤ 2 * π * ‖ξ‖ * A := by
    rw [norm_mul]
    exact mul_le_mul (norm_m hu ξ) ha (norm_nonneg _) (by positivity)
  have h2 : ‖m w ξ * hat (D u U) v ξ‖ ≤ 2 * π * ‖ξ‖ * A := by
    rw [norm_mul]
    exact mul_le_mul (norm_m hw ξ) ha' (norm_nonneg _) (by positivity)
  rw [show lead U v ξ u w - hat U (D u (D w v)) ξ =
    m u ξ * hat (D w U) v ξ + m w ξ * hat (D u U) v ξ - hat (D w (D u U)) v ξ by
      rw [twice hU hc hs hv, lead]; ring]
  refine (norm_sub_le _ _).trans ?_
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

/-- The pointwise matrix entry estimate. Only the coordinate directions
and their rotations are needed for the two derivative error bounds. -/
theorem bound (hU : ContDiff ℝ ∞ U) (hc : HasCompactSupport U)
    (hs : tsupport U ⊆ ball (0 : Source n) T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (j k : Fin n) (ξ : Source n)
    {A B : ℝ}
    (hA : ∀ u : Source n, (∃ i : Fin n, u = e i ∨ u = I • e i) →
      ‖𝓕 (fun x => (↑(fderiv ℝ U x u * v x) : ℂ)) ξ‖ ≤ A)
    (hB : ∀ u w : Source n, (∃ i : Fin n, u = e i ∨ u = I • e i) →
      (∃ i : Fin n, w = e i ∨ w = I • e i) →
      ‖𝓕 (fun x => (↑(fderiv ℝ (fun y => fderiv ℝ U y w) x u * v x) : ℂ)) ξ‖ ≤ B) :
    π ^ 2 * ‖ξ j‖ * ‖ξ k‖ * ‖𝓕 (fun x => (↑(U x * v x) : ℂ)) ξ‖ ≤
      ‖𝓕 (entry U v j k) ξ‖ + 4 * π * ‖ξ‖ * A + B := by
  have hn (u : Source n) (hu : ∃ i : Fin n, u = e i ∨ u = I • e i) : ‖u‖ = 1 := by
    obtain ⟨i,rfl|rfl⟩ := hu <;> simp [e, norm_smul]
  have h (u w : Source n) (hu : ∃ i : Fin n, u = e i ∨ u = I • e i)
      (hw : ∃ i : Fin n, w = e i ∨ w = I • e i) :=
    diff_le hU hc hs hv u w ξ (hn u hu) (hn w hw) (hA w hw) (hA u hu) (hB w u hw hu)
  have hdiff : ‖-(π : ℂ) ^ 2 * ξ j * conj (ξ k) * hat U v ξ - 𝓕 (entry U v j k) ξ‖ ≤
      4 * π * ‖ξ‖ * A + B := by
    rw [← symbol, transform_entry hU hc hs hv]
    exact diff_mix (h _ _ ⟨j,Or.inl rfl⟩ ⟨k,Or.inl rfl⟩)
      (h _ _ ⟨j,Or.inr rfl⟩ ⟨k,Or.inr rfl⟩)
      (h _ _ ⟨j,Or.inr rfl⟩ ⟨k,Or.inl rfl⟩)
      (h _ _ ⟨j,Or.inl rfl⟩ ⟨k,Or.inr rfl⟩)
  have hnorm := (norm_sub_norm_le _ _).trans hdiff
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_conj] at hnorm
  unfold hat at hnorm
  linarith

end
end SedenionicHopf.WindowSymbol
