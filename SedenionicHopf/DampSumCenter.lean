import SedenionicHopf.DampSum

/-!
# Centering the absolute planar deficit without contractivity
-/

namespace SedenionicHopf.DampSumCenter

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay BargmannInput
  ProjectiveHolomorphic ProjectiveMetric ProjectiveTranslation Chapter20WindowLift
  UniformProjectiveChart GaussianWindowCenter GaussianWindowNorms FourierPositive
  FourierTestMargin ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- Finite mean on an open disk centered at the origin. -/
def mean {d : ℕ} (f : Source 1 → Projectivization ℂ (Source d)) (r : ℝ) :=
  (∫ x in ball (0 : Source 1) r, |projectiveDeficit f x|) /
    volume.real (ball (0 : Source 1) r)

theorem nonneg {d : ℕ} (f : Source 1 → Projectivization ℂ (Source d)) (r : ℝ) :
    0 ≤ mean f r := div_nonneg (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg

/-- In complex dimension one, the absolute scalar error is itself
an admissible input to the local lift theorem at exponent one. -/
theorem centered {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source 1 → Projectivization ℂ (Source d)) {S : ℝ},
      let T := Q ^ 2
      0 < S → (∀ z ∈ ball (0 : Source 1) (Q ^ 3), HasHolomorphicLiftAt f z) →
      IntegrableOn (fun x => |projectiveDeficit f x|) (ball 0 (Q ^ 3)) →
      mean f (Q ^ 3) ≤ Q ^ 2 * Real.exp (-B * Q) →
      ∃ c : Source 1, let g := fun y => f (c + y)
        ∃ G : Source 1 → Source d,
        ∃ hg : Good T (C * Q ^ 14 * Real.exp (-B * Q)) G,
          (∀ y (hy : y ∈ ball (0 : Source 1) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = g y) ∧
          IntegrableOn (fun y => W S y * |projectiveDeficit g y|) (ball 0 T) ∧
          MeanIteration.mass T S g ≤ 4 * (S ^ 2 / 2) * mean f (Q ^ 3) := by
  obtain ⟨C,hC,h⟩ := Chapter20WindowLift.uniform 1 1 hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h 2, eventually_ge_atTop (80 : ℝ)] with Q hcenter hQ
  intro d f S T hS hf hi hmean
  have hp : 0 < Q := by linarith
  have he : pMean (fun z => |projectiveDeficit f z|) 1 (Q^3) = mean f (Q^3) := by
    simp only [pMean,mean,Real.rpow_one,inv_one]
  obtain ⟨c,hc,⟨G,hG,hn,hrep,hv⟩,_⟩ :=
    hcenter f (h := fun z => |projectiveDeficit f z|) (p := 1) hS le_rfl hf
      (.inr ⟨rfl,.inr rfl⟩) (by simpa only [Real.rpow_one] using hi)
      (by rw [he,one_mul]; exact hmean)
  refine ⟨c,G,⟨hG,hn,hv⟩,hrep,?_,?_⟩
  · simpa only [translate_deficit,Real.rpow_one] using hc.weighted_integrable
  have hw := hc.weighted
  rw [he] at hw
  simp only [Real.rpow_one,Nat.cast_one,Real.sqrt_one,mul_one,pow_one,div_one] at hw
  simp only [MeanIteration.mass,translate_deficit]
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (nonneg _ _))
  have ht : 1 + 80 / Q ≤ 2 := by linarith only [(div_le_one hp).mpr hQ]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

end
end SedenionicHopf.DampSumCenter
