import SedenionicHopf.OuterProjectionIntegral

/-!
# Modulation of a general Euclidean square-integrable function

Multiplication by a character is continuous on the entire Hilbert space.
The spectral translation identity thus extends from the dense Schwartz
domain, with all identities between representatives taken almost everywhere.
-/

namespace SedenionicHopf.OuterCapModulation

noncomputable section

open MeasureTheory Filter FourierPositive OuterProjectionFourier
open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

private theorem mem (y : V) (g : L²) :
    MemLp (fun x => phase x y * g x) 2 volume := by
  have hc : Continuous (fun x : V => phase x y) := by
    unfold phase
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner (continuous_const (y := y))))
  refine (Lp.memLp g).of_le
    (hc.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_phase,one_mul]

/-- Multiply a square-integrable function by the character of frequency y. -/
def modulate (y : V) (g : L²) : L² := (mem y g).toLp _

theorem modulate_ae (y : V) (g : L²) : ∀ᵐ x, modulate y g x = phase x y * g x :=
  (mem y g).coeFn_toLp

theorem continuous_modulate (y : V) : Continuous (modulate y) := by
  apply LipschitzWith.continuous (K := 1)
  refine lipschitzWith_iff_dist_le_mul.mpr fun g h => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (modulate y g) (modulate y h), Lp.coeFn_sub g h,
    modulate_ae y g, modulate_ae y h] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄, ← mul_sub, norm_mul, norm_phase, one_mul]

private def shift (y : V) : L² →ₗᵢ[ℂ] L² :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub_right volume y)

private theorem shift_ae (y : V) (g : L²) : ∀ᵐ ξ, shift y g ξ = g (ξ-y) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume y)

private theorem modulation (y : V) (g : L²) (ξ : V) :
    𝓕 (modulate y g : V → ℂ) ξ = 𝓕 (g : V → ℂ) (ξ-y) := by
  rw [← transform_volume, ← transform_volume, transform_eq, transform_eq]
  apply integral_congr_ae
  filter_upwards [modulate_ae y g] with x hx
  rw [hx, phase_symm x (ξ-y), phase_sub, map_mul, starRingEnd_self_apply,
    phase_symm ξ x, phase_symm y x, mul_assoc]

private theorem modulate_integrable (y : V) {g : L²} (hg : Integrable g) :
    Integrable (modulate y g) := by
  refine hg.norm.mono' (Lp.memLp _).aestronglyMeasurable ?_
  filter_upwards [modulate_ae y g] with x hx
  rw [hx,norm_mul,norm_phase,one_mul]

theorem fourier_modulate_ae (y : V) (g : L²) :
    ∀ᵐ ξ, fourier (modulate y g) ξ = fourier g (ξ-y) := by
  have he : fourier (modulate y g) = shift y (fourier g) := by
    refine dense_schwartz.induction_on g
      (isClosed_eq (fourier.continuous.comp (continuous_modulate y))
        ((shift y).continuous.comp fourier.continuous)) ?_
    intro a
    let f := a.toLp 2 volume
    have hi : Integrable f := a.integrable.congr (a.coeFn_toLp 2 volume).symm
    apply Lp.ext
    have hs := (measurePreserving_sub_right (volume : Measure V) y).quasiMeasurePreserving
    filter_upwards [OuterProjectionIntegral.fourier_integrable_ae _ (modulate_integrable y hi), shift_ae y (fourier f),
      hs.ae_eq (OuterProjectionIntegral.fourier_integrable_ae _ hi)] with ξ h₁ h₂ h₃
    exact h₁.trans ((modulation y f ξ).trans (h₂.trans h₃).symm)
  rw [he]
  exact shift_ae y (fourier g)

end
end SedenionicHopf.OuterCapModulation
