import SedenionicHopf.Chapter20ExactLift
import SedenionicHopf.Chapter20Polarization
import SedenionicHopf.FourierTestMargin
import SedenionicHopf.FourierSeparation
import SedenionicHopf.BallFourierBridge
import SedenionicHopf.ProjectiveTranslation
import SedenionicHopf.ProjectiveCapacity

/-!
# The local deficit bound in Theorem 20.5

The exact-rate lift theorem allows b = A / Q to vary with the target
dimension. Its polynomial order determines the separation margin. At this
margin, the pointwise overlap bound contradicts the scalar Fourier estimate.
All thresholds are chosen before the map and the center of the ball.
-/

namespace SedenionicHopf.Chapter20LocalGap

open Filter Metric MeasureTheory
open EuclideanWirtinger ExponentialAbsorption UniformProjectiveChart
  Chapter20MeanGeometry Chapter20MeanDeficit ProjectiveCapacity FourierTestMargin
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The exponent on the right of the transfer theorem. -/
def bound (B M Q : ℝ) : ℝ := B * Q + M * Real.sqrt (Q * Real.log Q)

theorem bound_pos {B M Q : ℝ} (hB : 0 < B) (hM : 0 < M) (hQ : 0 < Q) :
    0 < bound B M Q :=
  add_pos_of_pos_of_nonneg (mul_pos hB hQ) (mul_nonneg hM.le (Real.sqrt_nonneg _))

/-- Substituting the exact polynomial order from Lemma 20.3. -/
def correction (n : ℕ) (B : ℝ) : ℝ := FourierSeparation.shift n (6 * n + 4) B

theorem correction_eq (n : ℕ) (B : ℝ) :
    correction n B = 1 + Real.sqrt (4 * (B + 1) * (7 * (n : ℝ) + 8)) := by
  unfold correction FourierSeparation.shift
  push_cast
  ring_nf

theorem correction_pos (n : ℕ) (B : ℝ) : 0 < correction n B :=
  FourierSeparation.shift_pos _ _ _

variable {n : ℕ} [NeZero n]

/-- A sufficiently small centered mean deficit would produce an actual
holomorphic homogeneous field with Gaussian projector overlap up to the
interaction radius. The exponent B can be any positive real number. -/
theorem eventually_field {B : ℝ} (hB : 0 < B) :
    ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      let R := FourierMargin.radius B Q
      let U := ball (0 : Source n) (Q ^ 2 / 4)
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) →
        meanDeficit f (meanRadiusFactor n * Q ^ 2) ≤ Real.exp (-bound B (correction n B) Q) →
        ∃ G : Source n → EuclideanSpace ℂ (Fin d), DifferentiableOn ℂ G U ∧
          ∃ hG : ∀ z ∈ U, G z ≠ 0,
            (∀ z (hz : z ∈ U), Projectivization.mk ℂ (G z) (hG z hz) = f z) ∧
            ∀ z ∈ U, ∀ w ∈ U, ‖z - w‖ ≤ R →
              (Matrix.trace (ProjectiveProjector.projector (G z) *
                ProjectiveProjector.projector (G w))).re ≤
                Real.exp (-Real.pi * ‖z - w‖ ^ 2) + (Q ^ (n + 3))⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hC, hlift⟩ := Chapter20ExactLift.lemma_20_3_exact n
    (show 0 < B + 1 by positivity)
  have hsep := FourierSeparation.eventually_overlap n (6 * n + 4) hB hC.le
  have ht := tendsto_dimensionScale n hn
  filter_upwards [ht.eventually hsep, ht.eventually (eventually_ge_atTop (8 * (B + 1))),
    eventually_ge_atTop (1 : ℕ)] with d hs hsize hd
  let Q := dimensionScale n d
  let A := bound B (correction n B) Q
  have hQ : 4 ≤ Q := by change 8 * (B + 1) ≤ Q at hsize; linarith
  have hQ0 : 0 < Q := by linarith
  have hA : 0 < A := bound_pos hB (correction_pos n B) hQ0
  obtain ⟨_, hu, hR, hmain⟩ := hs
  change A ≤ (B + 1) * Q at hu
  have ha : 8 * A ≤ Q ^ 2 := by
    change 8 * (B + 1) ≤ Q at hsize
    nlinarith [mul_le_mul_of_nonneg_right hsize hQ0.le]
  dsimp only
  intro f hf hmean
  have hb : -(A / Q) * Q = -A := by rw [neg_mul, div_mul_cancel₀ _ hQ0.ne']
  have hmean' : meanDeficit f (meanRadiusFactor n * Q ^ 2) ≤
      Real.exp (-(A / Q) * Q) := by rw [hb]; exact hmean
  obtain ⟨G, hG, h0, hrep, hlog⟩ :=
    hlift d hd (A / Q) (div_pos hA hQ0) ((div_le_iff₀ hQ0).mpr hu) f hf hmean'
  have hsmall : ball (0 : Source n) (Q ^ 2 / 4) ⊆ ball 0 (Q ^ 2) :=
    ball_subset_ball (by nlinarith [sq_nonneg Q])
  refine ⟨G, hG.mono hsmall, fun z hz => h0 z (hsmall hz),
    fun z hz => hrep z (hsmall hz), ?_⟩
  intro z hz w hw hr
  apply hmain _ _ (norm_nonneg _) hr (ProjectiveProjector.overlap_le_one _ _)
  have he : ∀ x ∈ ball 0 (Q ^ 2), |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤
      C * Q ^ (6 * n + 4) * Real.exp (-A) := by
    intro x hx
    rw [← hb]
    exact hlog x hx
  exact Chapter20Polarization.polarization_bound hQ hA ha (by positivity) hG h0 he hz hw
    (hr.trans hR)

/-- A strict local deficit gap, uniform over every center of the ball.
This is the local assertion of Theorem 20.5. -/
theorem eventually_local_gap {a : SchwartzMap (Source n) ℂ}
    (ha : FourierPositive.HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (haReal : ∀ x, (a x).im = 0) (haSign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) :
    ∀ᶠ d : ℕ in atTop,
      let Q := dimensionScale n d
      ∀ f : Source n → Projectivization ℂ (EuclideanSpace ℂ (Fin d)),
        (∀ x, HasContractiveMetricAt f x) → ∀ c : Source n,
          Real.exp (-bound (exponent a) (correction n (exponent a)) Q) < meanDeficitAt f c (meanRadiusFactor n * Q ^ 2) := by
  have hB := exponent_pos ha h0
  have hfield := eventually_field (n := n) hB
  filter_upwards [eventually_test_margin ha h0, hfield, eventually_gt_atTop (0 : ℕ)]
    with d hmargin hG hd
  letI : NeZero d := ⟨hd.ne'⟩
  let Q := dimensionScale n d
  have hQ : 0 < Q := dimensionScale_pos n hd
  dsimp only
  intro f hf c
  obtain ⟨ht, hm⟩ := ProjectiveTranslation.translate_mean hf c (meanRadiusFactor n * Q ^ 2)
  by_contra! hbad
  obtain ⟨G, hg, hnz, _, hov⟩ := hG _ ht (hm.le.trans hbad)
  have hcomp := BallFourierBridge.quantitative_fourier_obstruction ha haReal haSign
    (FourierMargin.radius_pos hB hQ) (by positivity : 0 < Q ^ 2 / 4)
    (by positivity : 0 ≤ (Q ^ (n + 3))⁻¹) hg hnz hov
  exact (not_lt_of_ge hcomp) hmargin

end
end SedenionicHopf.Chapter20LocalGap
