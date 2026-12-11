import SedenionicHopf.BargmannInput
import SedenionicHopf.MeanKernel
import SedenionicHopf.ParsevalL1

/-!
# Passing pair estimates through Fourier inversion

A pointwise spectral overlap bound yields the corresponding quadratic
inequality on inverse transforms. Applying this to the ordered pairs
of packets gives a fourth moment estimate. Only square integrability
of the individual waves is needed.
-/

namespace SedenionicHopf.PacketPairFourier

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
open scoped Convolution Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private MeanKernel.convolution_fourier from SedenionicHopf.MeanKernel

variable {ι : Type} {C : ℝ}

private theorem transfer (s : Finset ι) (g : ι → Source 1 → ℂ)
    (hc : ∀ i ∈ s, Continuous (g i)) (hi : ∀ i ∈ s, Integrable (g i))
    (hh : ∀ i ∈ s, Integrable (𝓕 (g i)))
    (h : ∀ ξ, ‖∑ i ∈ s, g i ξ‖^2 ≤ C * ∑ i ∈ s, ‖g i ξ‖^2) :
    Integrable (fun x => ‖∑ i ∈ s, 𝓕 (g i) x‖^2) ∧
    Integrable (fun x => ∑ i ∈ s, ‖𝓕 (g i) x‖^2) ∧
    (∫ x, ‖∑ i ∈ s, 𝓕 (g i) x‖^2) ≤ C * ∫ x, ∑ i ∈ s, ‖𝓕 (g i) x‖^2 := by
  let G := fun ξ => ∑ i ∈ s, g i ξ
  have hGc : Continuous G := continuous_finset_sum s hc
  have hGi : Integrable G := integrable_finset_sum s hi
  have hG : 𝓕 G = fun x => ∑ i ∈ s, 𝓕 (g i) x := by
    ext x : 1
    simp only [G, Real.fourierIntegral_eq, Finset.smul_sum]
    rw [integral_finset_sum]
    exact fun i hi' => (Real.fourierIntegral_convergent_iff x).mpr (hi i hi')
  have hGh : Integrable (𝓕 G) := by
    rw [hG]
    exact integrable_finset_sum s hh
  have hi₂ := fun i (h' : i ∈ s) => ParsevalL1.integrable_norm_sq (hc i h') (hi i h') (hh i h')
  have hh₂ := fun i (h' : i ∈ s) => ParsevalL1.integrable_fourier_norm_sq (hi i h') (hh i h')
  have hsum := ParsevalL1.integrable_fourier_norm_sq hGi hGh
  rw [hG] at hsum
  refine ⟨hsum, integrable_finset_sum s hh₂, ?_⟩
  have hparseval := ParsevalL1.integral_norm_sq_eq hGc hGi hGh
  rw [hG] at hparseval
  rw [← hparseval]
  calc
    _ ≤ ∫ ξ, C * ∑ i ∈ s, ‖g i ξ‖^2 :=
      integral_mono (ParsevalL1.integrable_norm_sq hGc hGi hGh)
        ((integrable_finset_sum s hi₂).const_mul C) h
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum s hi₂, integral_finset_sum s hh₂]
      exact congrArg (C * ·) (Finset.sum_congr rfl fun i hi' =>
        ParsevalL1.integral_norm_sq_eq (hc i hi') (hi i hi') (hh i hi'))

def pair (f : ι → Source 1 → ℂ) (p : ι × ι) : Source 1 → ℂ :=
  f p.1 ⋆[ContinuousLinearMap.mul ℂ ℂ] f p.2

private theorem pair_lemma {a b : Source 1 → ℂ} (ha : Integrable a) (hb : Integrable b)
    (ha' : Integrable fun x => ‖𝓕⁻ a x‖^2) (hb' : Integrable fun x => ‖𝓕⁻ b x‖^2) :
    Integrable (𝓕 (a ⋆[ContinuousLinearMap.mul ℂ ℂ] b)) := by
  have h1 : Integrable (fun x => ‖𝓕 a x‖^2) := by
    simpa only [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg] using ha'.comp_neg
  have h2 : Integrable (fun x => ‖𝓕 b x‖^2) := by
    simpa only [Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg] using hb'.comp_neg
  refine (h1.add h2).mono'
    (FourierPositive.continuous_transform
      (ha.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hb)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [MeanKernel.convolution_fourier ha hb, norm_mul, Pi.add_apply]
  nlinarith [sq_nonneg (‖𝓕 a x‖-‖𝓕 b x‖), sq_nonneg ‖𝓕 a x‖, sq_nonneg ‖𝓕 b x‖]

/-- An overlap bound for the convolutions yields the sector estimate. -/
theorem fourth (s : Finset ι) (f : ι → Source 1 → ℂ)
    (hc : ∀ i ∈ s, Continuous (f i)) (hk : ∀ i ∈ s, HasCompactSupport (f i))
    (hL : ∀ i ∈ s, Integrable fun x => ‖𝓕⁻ (f i) x‖^2)
    (h : ∀ ξ, ‖∑ p ∈ s ×ˢ s, pair f p ξ‖^2 ≤ C * ∑ p ∈ s ×ˢ s, ‖pair f p ξ‖^2) :
    Integrable (fun x => ‖∑ i ∈ s, 𝓕⁻ (f i) x‖^4) ∧
    Integrable (fun x => (∑ i ∈ s, ‖𝓕⁻ (f i) x‖^2)^2) ∧
    (∫ x, ‖∑ i ∈ s, 𝓕⁻ (f i) x‖^4) ≤ C * ∫ x, (∑ i ∈ s, ‖𝓕⁻ (f i) x‖^2)^2 := by
  have hi : ∀ i ∈ s, Integrable (f i) :=
    fun i h' => (hc i h').integrable_of_hasCompactSupport (hk i h')
  have hpc : ∀ p ∈ s ×ˢ s, Continuous (pair f p) := by
    intro p hp
    obtain ⟨hi',hj⟩ := Finset.mem_product.mp hp
    exact (hk p.2 hj).continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
      (hi p.1 hi').locallyIntegrable (hc p.2 hj)
  have hpi : ∀ p ∈ s ×ˢ s, Integrable (pair f p) := by
    intro p hp
    obtain ⟨hi',hj⟩ := Finset.mem_product.mp hp
    exact (hi p.1 hi').integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (hi p.2 hj)
  have hph : ∀ p ∈ s ×ˢ s, Integrable (𝓕 (pair f p)) := by
    intro p hp
    obtain ⟨hi',hj⟩ := Finset.mem_product.mp hp
    exact pair_lemma (hi p.1 hi') (hi p.2 hj) (hL p.1 hi') (hL p.2 hj)
  obtain ⟨hl,hr,he⟩ := transfer (s ×ˢ s) (pair f) hpc hpi hph h
  have hleft (x : Source 1) :
      ‖∑ p ∈ s ×ˢ s, 𝓕 (pair f p) x‖^2 = ‖∑ i ∈ s, 𝓕 (f i) x‖^4 := by
    have hp : ∑ p ∈ s ×ˢ s, 𝓕 (pair f p) x = (∑ i ∈ s, 𝓕 (f i) x)^2 := by
      rw [sq, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi' => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        MeanKernel.convolution_fourier (hi i hi') (hi j hj) x
    rw [hp,norm_pow,← pow_mul]
  have hright (x : Source 1) :
      ∑ p ∈ s ×ˢ s, ‖𝓕 (pair f p) x‖^2 = (∑ i ∈ s, ‖𝓕 (f i) x‖^2)^2 := by
    rw [sq (∑ i ∈ s, ‖𝓕 (f i) x‖^2), Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [pair, MeanKernel.convolution_fourier (hi i hi') (hi j hj), norm_mul, mul_pow]
  simp only [hleft,hright] at hl hr he
  simp only [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  refine ⟨hl.comp_neg, hr.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun x => ‖∑ i ∈ s, 𝓕 (f i) x‖^4) volume,
    integral_neg_eq_self (fun x => (∑ i ∈ s, ‖𝓕 (f i) x‖^2)^2) volume]
  exact he

end
end SedenionicHopf.PacketPairFourier
