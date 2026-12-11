import SedenionicHopf.DampWitness
import SedenionicHopf.SliceBands

/-!
# Normalized band tests and packet multipliers in any complex dimension
-/

namespace SedenionicHopf.HopfTailWitness

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterProjectionFourier DampPlateau
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

open scoped SchwartzMap ComplexConjugate
open private OuterProjectionFourier.test from SedenionicHopf.OuterProjectionFourier
open private OuterProjectionIntegral.pair from SedenionicHopf.OuterProjectionIntegral

/-- A merely integrable input with square-integrable spectrum has a
representative in L². No continuity of the centered witness is assumed. -/
theorem lift {Φ : E → ℂ} (hi : Integrable Φ)
    (hs : Integrable fun ξ => ‖𝓕 Φ ξ‖^2) :
    ∃ u : L², ⇑u =ᵐ[volume] Φ ∧ ⇑(fourier u) =ᵐ[volume] 𝓕 Φ := by
  have hm : MemLp (𝓕 Φ) 2 volume := (memLp_two_iff_integrable_sq_norm
    (FourierPositive.continuous_transform hi).aestronglyMeasurable).mpr hs
  let u := fourier.symm (hm.toLp _)
  have hu : ⇑(fourier u) =ᵐ[volume] 𝓕 Φ := by
    unfold u
    rw [fourier.apply_symm_apply]
    exact hm.coeFn_toLp
  refine ⟨u,?_,hu⟩
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hi.locallyIntegrable
  intro g hd hc
  let t := OuterProjectionFourier.test g hd hc
  let T : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) := SchwartzMap.fourierTransformCLE ℂ
  have ht : 𝓕⁻ (T t) = (t : E → ℂ) := by
    rw [← SchwartzMap.fourierTransformCLE_symm_apply ℂ]
    exact congrArg (fun v : 𝓢(E, ℂ) => (v : E → ℂ)) (T.symm_apply_apply t)
  calc
    _ = (inner (t.toLp 2 volume) u : ℂ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [t.coeFn_toLp 2 volume] with x hx
      rw [hx,RCLike.inner_apply']
      change g x • u x = conj (g x : ℂ) * u x
      rw [Complex.conj_ofReal,Complex.real_smul]
    _ = ∫ ξ, conj (T t ξ) * 𝓕 Φ ξ := by
      rw [← fourier.inner_map_map, fourier_schwartz,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu,(T t).coeFn_toLp 2 volume] with ξ hξ h
      rw [RCLike.inner_apply',hξ]
      exact congrArg (fun z => conj z * 𝓕 Φ ξ) h
    _ = _ := by
      rw [← OuterProjectionIntegral.pair hi (T t),ht]
      change (∫ x, conj (g x : ℂ) * Φ x) = _
      simp only [Complex.conj_ofReal, Complex.real_smul]

variable {R r l : ℝ} {Φ : Source n → ℂ}

/-- Hilbert-space realization of the normalized test, preserving the
physical first moment and the Fourier energy. -/
theorem normalized (hR : 0 < R) (r l : ℝ) (hi : Integrable Φ)
    (hs : ∀ ξ, 2*R < ‖ξ‖ → 𝓕 Φ ξ = 0) :
    ∃ f : L², Integrable f ∧ (∫ x, ‖f x‖) = factor R r l * (∫ x, ‖Φ x‖) ∧
      (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
      (∀ᵐ ξ, ‖fourier f ξ‖^2 = Real.exp (π*r^2/l) / R^4 * ‖𝓕 Φ ξ‖^2) := by
  obtain ⟨u,hu,ht⟩ := lift hi (ParsevalL1.integrable_fourier_norm_sq hi
    (SliceBands.integrability hi hs l).1)
  let c := (factor R r l : ℂ)
  have hn : ‖c‖ = factor R r l := by
    unfold c factor
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he : ∀ᵐ ξ, fourier (c • u) ξ = c * 𝓕 Φ ξ := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (fourier u),ht] with ξ hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul]
  have hg : ⇑(c • u) =ᵐ[volume] fun x => c * Φ x := by
    filter_upwards [Lp.coeFn_smul c u,hu] with x hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul]
  refine ⟨c • u,(hi.const_mul c).congr hg.symm,?_,he,?_⟩
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx,norm_mul,hn]
  · filter_upwards [he] with ξ h
    rw [h,norm_mul,mul_pow,hn,DampWitness.sq_factor]

/-- Project the normalized test onto each of the chosen caps. -/
theorem project {ι : Type} {s : Finset ι} {m : ι → E → ℝ} (f : L²)
    (hc : ∀ i ∈ s, Measurable (m i)) (hn : ∀ i ∈ s, ∀ ξ, 0 ≤ m i ξ)
    (hb : ∀ i ∈ s, ∀ ξ, m i ξ ≤ 1) :
    ∃ a : ι → L², ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ := by
  have ex (i : ι) : ∃ a : L², i ∈ s → ∀ᵐ ξ, fourier a ξ = (m i ξ : ℂ) * fourier f ξ := by
    by_cases hi : i ∈ s
    · have h : MemLp (fun ξ => (m i ξ : ℂ) * fourier f ξ) 2 volume := by
        refine (Lp.memLp (fourier f)).mono
          ((Complex.continuous_ofReal.measurable.comp (hc i hi)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (fourier f))) ?_
        filter_upwards with ξ
        change ‖(m i ξ : ℂ) * fourier f ξ‖ ≤ _
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn i hi ξ)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb i hi ξ)
      refine ⟨fourier.symm (h.toLp _),fun _ => ?_⟩
      rw [fourier.apply_symm_apply]
      exact h.coeFn_toLp
    · exact ⟨0,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice ex

end
end SedenionicHopf.HopfTailWitness
