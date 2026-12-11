import SedenionicHopf.OuterProjection
import SedenionicHopf.OuterProjectionIntegral
import SedenionicHopf.OuterCapModulation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Addition of half-space Fourier supports

For square-integrable factors the Fourier integral of the product at one
frequency is a Hilbert-space pairing with a modulated conjugate. Plancherel
then separates the two supports below the sum of the thresholds.
-/

namespace SedenionicHopf.OuterProjectionSupport

open MeasureTheory Filter OuterProjectionFourier OuterProjectionIntegral
  OuterProjectionConj OuterProjection OuterCapModulation
open scoped FourierTransform RealInnerProductSpace ComplexConjugate Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- Essential Fourier support in a closed half-space. -/
def Supported (θ : V) (a : ℝ) (f : L²) : Prop :=
  ∀ᵐ ξ : V, ⟪ξ, θ⟫ < a → fourier f ξ = 0

variable {f g h : Lp ℂ 2 (volume : Measure V)} {θ : V} {a b : ℝ}

theorem supported_project (θ : V) (f : L²) : Supported θ 0 (project θ f) := by
  filter_upwards [fourier_project_ae θ f] with ξ hξ h
  exact hξ.trans (if_neg (not_lt_of_ge h.le))

theorem supported_zero (θ : V) (a : ℝ) : Supported θ a 0 := by
  unfold Supported
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 volume] with ξ hξ _
  exact hξ

theorem Supported.add (hf : Supported θ a f) (hg : Supported θ a g) :
    Supported θ a (f + g) := by
  unfold Supported at *
  rw [map_add]
  filter_upwards [hf, hg, Lp.coeFn_add (fourier f) (fourier g)] with ξ h₁ h₂ h₃ hξ
  rw [h₃, Pi.add_apply, h₁ hξ, h₂ hξ, add_zero]

theorem Supported.smul (hf : Supported θ a f) (c : ℂ) : Supported θ a (c • f) := by
  unfold Supported at *
  rw [map_smul]
  filter_upwards [hf, Lp.coeFn_smul c (fourier f)] with ξ h₁ h₂ hξ
  rw [h₂, Pi.smul_apply, h₁ hξ, smul_zero]

theorem supported_limit {u : ℕ → L²} (hu : ∀ n, Supported θ a (u n))
    (ht : Tendsto u atTop (𝓝 f)) : Supported θ a f := by
  have h : Tendsto (fun n ↦ fourier (u n)) atTop (𝓝 (fourier f)) :=
    (fourier.continuous.tendsto f).comp ht
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  unfold Supported at *
  filter_upwards [hσ, ae_all_iff.mpr hu] with ξ h₁ h₂ hξ
  exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr
    (fun n ↦ (h₂ (σ n) hξ).symm))

/-- Vanishing at every frequency below the summed offsets, even when the
product is merely integrable. -/
theorem Supported.integral_mul (hf : Supported θ a f) (hg : Supported θ b g)
    (y : V) (hy : ⟪y, θ⟫ < a + b) : 𝓕 (fun x ↦ f x * g x) y = 0 := by
  let t := modulate y (conjugate f)
  have he : 𝓕 (fun x ↦ f x * g x) y = (inner t g : ℂ) := by
    rw [← FourierPositive.transform_volume, FourierPositive.transform_eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [modulate_ae y (conjugate f), conjugate_ae f] with x h₁ h₂
    unfold t
    rw [RCLike.inner_apply', h₁, h₂, map_mul, Complex.conj_conj, mul_assoc]
  rw [he, ← fourier.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  have hs := (measurePreserving_sub_right (volume : Measure V) y).quasiMeasurePreserving
  have hn := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  unfold Supported at hf hg
  filter_upwards [fourier_modulate_ae y (conjugate f), hs.ae (fourier_conjugate_ae f),
    hs.ae (hn.ae hf), hg] with ξ h₁ h₂ h₃ h₄
  by_cases hξ : ⟪ξ, θ⟫ < b
  · rw [h₄ hξ, inner_zero_right]
    rfl
  · have hlt : ⟪-(ξ - y), θ⟫ < a := by
      rw [inner_neg_left, inner_sub_left]
      linarith
    unfold t
    rw [h₁, h₂, h₃ hlt, map_zero, inner_zero_left]
    rfl

/-- Products landing in `L²` inherit the summed Fourier threshold. -/
theorem Supported.mul (hf : Supported θ a f) (hg : Supported θ b g)
    (he : ∀ᵐ x, h x = f x * g x) : Supported θ (a + b) h := by
  have hi : Integrable h := ((Lp.memLp f).integrable_mul (Lp.memLp g)).congr (EventuallyEq.symm he)
  filter_upwards [fourier_integrable_ae h hi] with y h₁ hy
  rw [h₁, ← hf.integral_mul hg y hy, ← FourierPositive.transform_volume,
    ← FourierPositive.transform_volume, FourierPositive.transform_eq, FourierPositive.transform_eq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end SedenionicHopf.OuterProjectionSupport
