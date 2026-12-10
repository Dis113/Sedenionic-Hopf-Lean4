import SedenionicHopf.WindowStep
import SedenionicHopf.WindowDerivatives
import SedenionicHopf.WindowIteration

/-!
# The iterated commutator for a genuine lift

The unmodified window satisfies |W θ| ≤ W, keeping the leading
coefficient equal to one. For every differentiated window, use the
uniform profile estimate. The last terms only require a bound on
the potential itself.
-/

namespace SedenionicHopf.WindowCommutator

open MeasureTheory Metric EuclideanWirtinger WindowStep WindowNorm WindowDerivatives
  GaussianWindowNorms GaussianCutoff WindowDecay ControlledHolomorphicGauge
  MetricDiscrepancy BargmannInput
open scoped Real ContDiff FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {κ Q S T ε Z C : ℝ} {G : Source n → Source d}
  {f : Source n → Projectivization ℂ (Source d)} {A : Set (Source n)}
  {U : Source n → ℝ}

private theorem terminal (hS : 0 < S) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hA : MeasurableSet A) (hl : ∀ ξ ∈ A, ‖ξ‖ ^ 2 ≤ Q ^ 2)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G) (h : ∀ x, |U x| ≤ C * W S x) :
    Bound A (spectral U (potentialError G))
      (C * (π ^ 2 * Q ^ 2 * ε * Real.sqrt ((S ^ 2 / 2) ^ n))) := by
  have ht := WindowPhysical.terminal A hU hg hC h hS hε
  have h' := scale (by positivity : 0 ≤ π ^ 2 * Q ^ 2) ht
  refine weaken (dominate hA h' ?_ (fun _ => by unfold spectral; positivity) ?_)
    (le_of_eq (by ring))
  · exact (continuous_const.mul (continuous_id.norm.pow 2)).mul ht.1
  · intro ξ hξ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl ξ hξ)
      (sq_nonneg _)) (norm_nonneg _)

private theorem commute (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hA : MeasurableSet A)
    (hl : ∀ ξ ∈ A, 4 * π * ‖ξ‖ ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2) ∧
      1 ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2))
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hg : Good T ε G) (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T),
      Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y)
    (hi : IntegrableOn (fun x => W S x ^ 2 * hs f x ^ 2) (ball 0 T))
    (h : ∀ x, |U x| ≤ C * W S x) (b : ℝ)
    (h1 : ∀ u : Source n, ‖u‖ ≤ 1 →
      Bound A (spectral (fun x => fderiv ℝ U x u) (potentialError G)) b)
    (h2 : ∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      Bound A (spectral (fun x => fderiv ℝ (fun y => fderiv ℝ U y w) x u) (potentialError G)) b) :
    Bound A (spectral U (potentialError G))
      (C * (π * Real.sqrt (∫ x in ball (0 : Source n) T, W S x ^ 2 * hs f x ^ 2)) +
        factor n * Z / Real.sqrt Q * b) := by
  have hm := WindowPhysical.bound A hU hg hrep hi hC h
  exact weaken (step hA hU (BargmannInput.smooth hg) (by positivity) hl hm h1 h2)
    (le_of_eq (by ring))

/-- Keep the exact undifferentiated matrix term and exhibit all polynomial
factors in the terminal error before choosing the depth of iteration. -/
theorem iterate (m : ℕ) (hQ : 1 ≤ Q) (hS : 0 < width κ Q) (hε : 0 ≤ ε)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hA : MeasurableSet A)
    (hl : ∀ ξ ∈ A, ‖ξ‖ ^ 2 ≤ Q ^ 2 ∧
      4 * π * ‖ξ‖ ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2) ∧
      1 ≤ Z / Real.sqrt Q * (π ^ 2 * ‖ξ‖ ^ 2)) :
    let T := Q ^ 2
    let S := width κ Q
    let U := fun x : Source n => W S x * theta T x
    let D := factor n * Z
    let L := D * WindowIteration.cost C D m
    let P := π ^ 2 * Q ^ 2 * ε * Real.sqrt ((S ^ 2 / 2) ^ n)
    (∀ l : List (Source n), l.length ≤ 2 * (m + 1) → (∀ u ∈ l, ‖u‖ ≤ 1) →
      ∀ x, |Ds l U x| ≤ C * (Q⁻¹) ^ l.length * W S x) →
    ∀ hg : Good T ε G, (∀ y (hy : y ∈ ball (0 : Source n) T),
      Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
    IntegrableOn (fun x => W S x ^ 2 * hs f x ^ 2) (ball 0 T) →
    let M := π * Real.sqrt (∫ x in ball (0 : Source n) T, W S x ^ 2 * hs f x ^ 2)
    Bound A (spectral U (potentialError G))
      (M + L / (Q * Real.sqrt Q) * (M + (Q⁻¹) ^ m * P)) := by
  intro T S U D L P hd hg hr hi M
  have hq := zero_lt_one.trans_le hQ
  have hU := regular n S (show 0 < T by unfold T; positivity)
  have hu (x : Source n) : |U x| ≤ 1 * W S x := by
    have hw : 0 ≤ W S x := (Real.exp_pos _).le
    rw [show U x = W S x * theta T x from rfl,
      abs_of_nonneg (mul_nonneg hw (theta_nonneg _ _)), one_mul]
    exact mul_le_of_le_one_right hw (theta_le_one _ _)
  let F := fun l => spectral (Ds l U) (potentialError G)
  refine WindowIteration.iterate (F := F) m hQ hC (mul_nonneg (factor_nonneg _) hZ)
    (show 0 ≤ M by unfold M; positivity) (show 0 ≤ P by unfold P; positivity) ?_ ?_ ?_
  · intro l hk hl'
    exact terminal hS hε (by positivity : 0 ≤ C * (Q⁻¹) ^ l.length)
      hA (fun ξ hξ => (hl ξ hξ).1) (regular_Ds hU l) hg (hd l hk hl')
  · intro l hk hl' b h1 h2
    exact commute hZ (by positivity : 0 ≤ C * (Q⁻¹) ^ l.length) hA
      (fun ξ hξ => (hl ξ hξ).2) (regular_Ds hU l) hg hr hi (hd l hk hl') b h1 h2
  · intro b h1 h2
    have h := commute hZ zero_le_one hA (fun ξ hξ => (hl ξ hξ).2) hU hg hr hi hu b h1 h2
    rw [one_mul] at h
    exact h

end
end SedenionicHopf.WindowCommutator
