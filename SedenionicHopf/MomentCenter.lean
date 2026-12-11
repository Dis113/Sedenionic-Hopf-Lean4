import SedenionicHopf.MomentPhysical
import SedenionicHopf.DampSumCenter

/-!
# Centering the planar error moments without contractivity
-/

namespace SedenionicHopf.MomentCenter

open Filter MeasureTheory Metric EuclideanWirtinger WindowDecay BargmannInput
  ProjectiveHolomorphic ProjectiveMetric ProjectiveTranslation Chapter20WindowLift
  UniformProjectiveChart GaussianWindowCenter GaussianWindowNorms FourierPositive
  FourierTestMargin ShellScales
open scoped Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def mean {d : ℕ} (p : ℝ) (f : Source 1 → Projectivization ℂ (Source d)) (r : ℝ) :=
  pMean (fun z => |projectiveDeficit f z|) p r

theorem nonneg {d : ℕ} (p : ℝ) (f : Source 1 → Projectivization ℂ (Source d)) (r : ℝ) :
    0 ≤ mean p f r := Real.rpow_nonneg (div_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg) _

/-- One and the same center controls the potential and the weighted p-th moment. -/
theorem centered {B p : ℝ} (hB : 0 < B) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ {d : ℕ} (f : Source 1 → Projectivization ℂ (Source d)) {S : ℝ},
      let T := Q ^ 2
      0 < S → (∀ z ∈ ball (0 : Source 1) (Q ^ 3), HasHolomorphicLiftAt f z) →
      IntegrableOn (fun x => |projectiveDeficit f x| ^ p) (ball 0 (Q ^ 3)) →
      mean p f (Q ^ 3) ≤ Q ^ 2 * Real.exp (-B * Q) →
      ∃ c : Source 1, let g := fun y => f (c + y)
        ∃ G : Source 1 → Source d,
        ∃ hg : Good T (C * Q ^ 14 * Real.exp (-B * Q)) G,
          (∀ y (hy : y ∈ ball (0 : Source 1) T),
            Projectivization.mk ℂ (G y) (hg.2.1 y hy) = g y) ∧
          IntegrableOn (fun y => W S y ^ p * |projectiveDeficit g y| ^ p) (ball 0 T) ∧
          MomentPhysical.mass p T S g ≤ 4 * (S ^ 2 / 2) ^ (1/p) * mean p f (Q ^ 3) := by
  obtain ⟨C,hC,h⟩ := Chapter20WindowLift.uniform 1 1 hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h 2, eventually_ge_atTop (80 : ℝ)] with Q hcenter hQ
  intro d f S T hS hf hi hmean
  have hq : 0 < Q := by linarith
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨c,hc,⟨G,hG,hn,hrep,hv⟩,_⟩ :=
    hcenter f (h := fun z => |projectiveDeficit f z|) hS hp hf
      (.inr ⟨rfl,.inr rfl⟩) hi (by rw [one_mul]; exact hmean)
  refine ⟨c,G,⟨hG,hn,hv⟩,hrep,?_,?_⟩
  · simpa only [translate_deficit] using hc.weighted_integrable
  have hw := hc.weighted
  simp only [Nat.cast_one,Real.sqrt_one,mul_one,pow_one] at hw
  let V := S ^ 2 / 2
  have hv' : 0 ≤ V := by unfold V; positivity
  have hm := nonneg p f (Q^3)
  have ht : 1 + 80 / Q ≤ 2 := by linarith only [(div_le_one hq).mpr hQ]
  have hc' : (1 + 80 / Q) * (2/p * V) ≤ 4 * V := by
    calc
      _ ≤ 2 * (2 * V) := by
        have hj := div_le_self (by norm_num : (0:ℝ) ≤ 2) hp
        gcongr
      _ = _ := by ring
  simp only [MomentPhysical.mass,translate_deficit,one_div]
  have he : (4 * V * mean p f (Q^3) ^ p) ^ p⁻¹ ≤
      4 * V ^ p⁻¹ * mean p f (Q^3) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hm hp₀.ne',
      Real.mul_rpow (by positivity) hv']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ hp))
        (by positivity)) hm
  exact (Real.rpow_le_rpow (integral_nonneg fun _ => mul_nonneg
    (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity))
    (hw.trans (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hm _))) (by positivity)).trans he

end
end SedenionicHopf.MomentCenter
