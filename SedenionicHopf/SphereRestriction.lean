import SedenionicHopf.SphereSupport
import SedenionicHopf.SphereCutoff
import SedenionicHopf.Chapter20HopfDirections

/-!
# Localization of the correction for the sampled packets in Theorem 20.19

Both factors of the physical window cost a total of 2/R in the
directional threshold. The original tail estimate therefore pays for
the full translated energy of the restricted tests.
-/

namespace SedenionicHopf.SphereRestriction

open MeasureTheory EuclideanWirtinger OuterProjection OuterProjectionFourier OuterProjectionSupport
  Chapter20HopfDirections SphereWindow Finset
open OuterBudget (Bound)
open SphereSupport (correction)
open scoped SchwartzMap RealInnerProductSpace FourierTransform ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Integrate the energy of the restricted tests with the same window
as the pairing. The normalization introduces no further constant. -/
theorem energy {χ : E → ℝ} {R c W : ℝ} {s : Finset ι} {θ : ι → E} {f : L²}
    (hR : 0 < R) (hi : Integrable fun z => χ z ^ 2) (hn : (∫ z, χ z ^ 2) = 1)
    (ht : (∑ i ∈ s, ∫ ξ in {ξ | c ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ W) :
    Bound (plane n R) (fun t => χ (scaled R t.1 t.2)^2 *
      ∑ i ∈ s, ‖SphereSupport.restrict c (θ i) f t.2‖^2) W := by
  let u i := SphereSupport.restrict c (θ i) f
  apply window hR hi hn (u := fun x => ∑ i ∈ s, ‖u i x‖^2)
  have hj i (_ : i ∈ s) : Integrable (fun x => ‖u i x‖^2) :=
    (Lp.memLp _).norm.integrable_sq
  refine ⟨integrable_finset_sum s hj, fun _ => sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  rw [integral_finset_sum s hj]
  exact le_trans (le_of_eq (sum_congr rfl fun i _ =>
    SphereSupport.integral_restrict c (θ i) f)) ht

/-- The two assertions use a common half-space for each direction.
The correction identity holds at every center for any representative
of the logarithmic height. -/
def Localized (χ : E → ℝ) (R c W : ℝ) (s : Finset ι) (θ : ι → E)
    (a : ι → L²) (f : L²) : Prop :=
  Bound (plane n R) (fun t => χ (scaled R t.1 t.2)^2 *
      ∑ i ∈ s, ‖SphereSupport.restrict c (θ i) f t.2‖^2) W ∧
  ∀ (D : ℕ) (A : ℝ) (y : E) (F : L²),
    (∀ᵐ x, F x = (SphereLog.H D R A f (y,x) : ℂ)) →
    ∀ i ∈ s, ∃ b : L²,
      (∀ᵐ x, b x = correction (fun z => χ (scaled R y z)) (a i) (project (θ i) F) x) ∧
      Supported (θ i) c b ∧
      (∫ x, f x * conj (b x)) = ∫ x, SphereSupport.restrict c (θ i) f x * conj (b x)

/-- Specialize the support calculation to the cap cover with width 24. -/
theorem localized {χ : 𝓢(E, ℝ)} {N : ℕ} {R l j W B P : ℝ} {s : Finset ι}
    {θ : ι → E} {m : ι → E → ℝ} {f : L²} {a : ι → L²}
    (hR : 0 < R) (hi : Integrable fun z => χ z ^ 2) (hn : (∫ z, χ z ^ 2) = 1)
    (hs : ∀ ξ, 1 ≤ ‖ξ‖ → 𝓕 (GaussianSchwartz.ofRealSchwartz χ) ξ = 0)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hc : Covered N R l j B P s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (ht : (∑ i ∈ s, ∫ ξ in {ξ | l*Real.sqrt (R^2-j)-(24+2)/R ≤ ⟪ξ,θ i⟫},
      ‖fourier f ξ‖^2) ≤ W) :
    Localized χ R (l*Real.sqrt (R^2-j)-(24+2)/R) W s θ a f := by
  refine ⟨energy hR hi hn ht, ?_⟩
  intro D A y F hF i hmem
  obtain ⟨_,_,_,hsup,_⟩ := hc
  have ha' : ∀ᵐ ξ, fourier (a i) ξ ≠ 0 →
      ξ ∈ HopfCapChart.cap R (l*Real.sqrt (R^2-j)) 24 (θ i) := by
    filter_upwards [ha i hmem] with ξ hξ
    intro hx
    apply hsup i hmem ξ
    intro hz
    exact hx (by rw [hξ,hz,Complex.ofReal_zero,zero_mul])
  obtain ⟨u,hu,hu'⟩ := SphereCutoff.scaled_packet hs hR y
  obtain ⟨C,hC,hχ⟩ := decay_bound χ 0
  have hk : ∀ x, ‖χ (scaled R y x)‖ ≤ Real.sqrt C := by
    intro x
    apply (Real.le_sqrt (norm_nonneg _) hC).2
    simpa only [Real.norm_eq_abs,sq_abs,Nat.mul_zero,pow_zero,one_mul] using hχ (scaled R y x)
  obtain ⟨b,hb,hsb⟩ := SphereSupport.shifted (φ := fun x => χ (scaled R y x))
    hk ⟨u,hu,hu' _ (hθ i hmem)⟩ ha' (hθ i hmem) hF
  exact ⟨b,hb,hsb,SphereSupport.pairing hsb f⟩

end
end SedenionicHopf.SphereRestriction
