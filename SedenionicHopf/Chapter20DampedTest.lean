import SedenionicHopf.Chapter20Directional

/-!
# The optimized annular test in the proof of Theorem 20.17
-/

namespace SedenionicHopf.Chapter20DampedTest

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterTail OuterProjectionFourier Chapter20Directional Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open Finset
open scoped ComplexConjugate

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Equalize the two terms of (outertest34) for p = 1, treating zero
input separately to avoid any restriction on the normalized error. -/
theorem threshold {L ε : ℝ} (hL : 0 < L) (he : 0 ≤ ε) :
    ∃ A : ℝ, 0 < A ∧ L * A * (ε / A) ^ (1/2:ℝ) + (L * (ε / A)) ^ (1/4:ℝ) =
      2 * (Real.sqrt L * ε ^ (1/3:ℝ)) := by
  rcases he.eq_or_lt with h | h
  · subst ε
    exact ⟨1,one_pos,by norm_num [Real.zero_rpow]⟩
  let u := ε ^ (1/3:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have he' : u^3 = ε := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul h.le]
    norm_num
  let A := 1 / (L * u)
  have ha : 0 < A := by unfold A; positivity
  have hx : ε / A = L * u ^ 4 := by
    unfold A
    rw [← he']
    field_simp
    ring
  have hs : (L * (L * u ^ 4)) ^ (1/4:ℝ) = Real.sqrt L * u := by
    rw [show L * (L * u ^ 4) = (Real.sqrt L * u)^4 by
      rw [mul_pow,show Real.sqrt L ^ 4 = (Real.sqrt L ^ 2)^2 by ring,Real.sq_sqrt hL.le]
      ring]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨A,ha,?_⟩
  rw [hx,hs,← Real.sqrt_eq_rpow,Real.sqrt_mul hL.le,
    show u ^ 4 = (u ^ 2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  change _ = 2 * (Real.sqrt L * u)
  unfold A
  field_simp
  ring

/-- Plancherel with a nonnegative cover. Multiplier identities and
coverage only have to hold almost everywhere. -/
theorem cover {ι : Type} {s : Finset ι} {a : ι → L²} {f : L²}
    {m : ι → E → ℝ} {S : Set E} (hs : MeasurableSet S)
    (h0 : ∀ i ∈ s, ∀ᵐ ξ, 0 ≤ m i ξ)
    (hm : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (hc : ∀ᵐ ξ, ξ ∈ S → 1 ≤ ∑ i ∈ s, m i ξ) :
    (∫ ξ in S, ‖fourier f ξ‖^2) ≤ ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ := by
  let F (i : ι) (ξ : E) := (inner (fourier (a i) ξ) (fourier f ξ) : ℂ)
  have hi (i : ι) (_ : i ∈ s) : Integrable (F i) :=
    L2.integrable_inner (𝕜 := ℂ) (fourier (a i)) (fourier f)
  have ht := integrable_finset_sum s hi
  have hpair : (∫ x, f x * conj (∑ i ∈ s, a i x)) = ∫ ξ, ∑ i ∈ s, F i ξ := by
    rw [OuterTree.sum_pairing,integral_finset_sum s hi]
    exact sum_congr rfl fun i _ => (fourier.inner_map_map (a i) f).symm
  rw [hpair,← integral_indicator hs]
  refine le_trans ?_ ((integral_re ht).trans_le (Complex.re_le_norm _))
  refine integral_mono_ae ((Lp.memLp (fourier f)).norm.integrable_sq.indicator hs) ht.re ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr h0,
    (ae_ball_iff s.countable_toSet).mpr hm,hc] with ξ h0' hm' hc'
  have he : (∑ i ∈ s, F i ξ) = ((∑ i ∈ s, m i ξ : ℝ) : ℂ) * (‖fourier f ξ‖^2 : ℝ) := by
    rw [Complex.ofReal_sum,Finset.sum_mul]
    refine sum_congr rfl fun i hi' => ?_
    unfold F
    rw [RCLike.inner_apply',hm' i hi',map_mul,Complex.conj_ofReal,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  change _ ≤ (∑ i ∈ s, F i ξ).re
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]
  by_cases hξ : ξ ∈ S
  · rw [Set.indicator_of_mem hξ]
    exact le_mul_of_one_le_left (sq_nonneg _) (hc' hξ)
  · rw [Set.indicator_of_not_mem hξ]
    exact mul_nonneg (sum_nonneg h0') (sq_nonneg _)

/-- The annular inequality used after (fj34). The cover may be any
finite nonnegative family satisfying the packet and tail estimates. -/
theorem annular {c δ M D : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {R r V : ℝ},
      1 ≤ R → δ * R ≤ r → r ≤ 2 * R → 0 < V →
      ∀ (s : Finset ι) (θ : ι → E) (a : ι → L²) (f : L²) (m : ι → E → ℝ) (S : Set E),
      MeasurableSet S → Integrable f →
      (∀ i ∈ s, ∀ᵐ ξ, 0 ≤ m i ξ) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) →
      (∀ᵐ ξ, ξ ∈ S → 1 ≤ ∑ i ∈ s, m i ξ) →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) →
      (∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
      (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ D * V →
      Integrable (fun x => (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) →
      (∫ x, (∑ i ∈ s, tubeEnergy R (a i) (θ i) x) ^ 2) ≤ D * V * Real.log (2*R) →
      (∑ i ∈ s, ∫ ξ in {ξ | r - (M+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D * V →
      (∫ ξ in S, ‖fourier f ξ‖^2) / V ≤
        C * Real.sqrt (Real.log (2*R)) * ((∫ x, ‖f x‖) / V) ^ (1/3:ℝ) := by
  obtain ⟨K,hK,h⟩ := lemma_20_18 hc hδ hM hD
  refine ⟨K*2,by positivity,?_⟩
  intro ι R r V hR hr hr' hV s θ a f m S hs hf h0 hm hcover hθ hsep ha hu hi hw hd
  have he : eta V 1 f = (∫ x, ‖f x‖) / V := by
    simp only [eta,div_one,Real.rpow_one,Real.rpow_neg_one,inv_mul_eq_div]
  have hl : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have hn : 0 ≤ (∫ x, ‖f x‖) / V :=
    div_nonneg (integral_nonneg fun _ => norm_nonneg _) hV.le
  obtain ⟨A,hA,heq⟩ := threshold hl hn
  have hf' : Integrable (fun x => ‖f x‖ ^ (1:ℝ)) := by simpa using hf.norm
  have ht := h hR hr hr' hV le_rfl (by norm_num) s θ a f hθ hsep ha hu hi hw hf' hd A hA
  simp only [he,Real.rpow_one,heq] at ht
  exact (div_le_div_of_nonneg_right (cover hs h0 hm hcover) hV.le).trans
    (ht.trans_eq (by ring))

end
end SedenionicHopf.Chapter20DampedTest
