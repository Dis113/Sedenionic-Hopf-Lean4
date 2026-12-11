import SedenionicHopf.MeanStep
import SedenionicHopf.MeanPhysical
import SedenionicHopf.WindowDerivatives
import SedenionicHopf.WindowIteration

/-!
# Iterating the localized scalar commutator for a holomorphic lift

The scale of each differentiated window provides at least one factor
Q⁻¹ per step. We keep the undifferentiated term separate so its coefficient
is independent of the order of the final error estimate.
-/

namespace SedenionicHopf.MeanIteration

open MeasureTheory Metric EuclideanWirtinger MeanNorm MeanSymbol MeanMultiplier
  WindowDerivatives GaussianWindowNorms GaussianCutoff WindowDecay
  ControlledHolomorphicGauge BargmannInput ProjectiveMetric UniformProjectiveChart
open scoped Real ContDiff FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} [NeZero n] {κ Q R T S ε C K : ℝ} {G : Source n → Source d}
  {f : Source n → Projectivization ℂ (Source d)} {U : Source n → ℝ}

def mass (T S : ℝ) (f : Source n → Projectivization ℂ (Source d)) : ℝ :=
  ∫ x in ball (0 : Source n) T, W S x * |projectiveDeficit f x|

omit [NeZero n] in
theorem mass_nonneg (T S : ℝ) (f : Source n → Projectivization ℂ (Source d)) :
    0 ≤ mass T S f :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

private theorem commute (hR : 1 ≤ R) (hk : Kernels n K R)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball (0 : Source n) T)
    (hg : Good T ε G) (hrep : ∀ y (hy : y ∈ ball (0 : Source n) T),
      Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y)
    (hi : IntegrableOn (fun x => W S x * |projectiveDeficit f x|) (ball 0 T))
    (hC : 0 ≤ C) (hm : ∀ x, |U x| ≤ C * W S x)
    (b : ℝ) (h1 : ∀ u : Source n, ‖u‖ ≤ 1 →
      Bound (localized R (hat (D u U) (potentialError G))) b)
    (h2 : ∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      Bound (localized R (hat (D u (D w U)) (potentialError G))) b) :
    Bound (localized R (hat U (potentialError G)))
      (C * (K * (π * n * mass T S f)) + MeanStep.factor n K * b) := by
  obtain ⟨hp,hl⟩ := MeanPhysical.bound_abs hU hg hrep hi hC hm
  have ht : Bound (𝓕 (trace U (potentialError G))) (C * (π * n * mass T S f)) :=
    ⟨_,hp,rfl,hl⟩
  rw [mul_left_comm C K]
  exact MeanStep.step hR hk hU (BargmannInput.smooth hg) ht h1 h2

theorem iterate (m : ℕ) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 0 < width κ Q) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hk : Kernels n K R) (hC : 0 ≤ C) :
    let T := Q ^ 2
    let S := width κ Q
    let U := fun x : Source n => W S x * theta T x
    let F := MeanStep.factor n K
    let L := F * WindowIteration.cost C F m
    let P := R ^ 2 * (K * (ε * (S ^ 2) ^ n))
    (∀ l : List (Source n), l.length ≤ 2 * (m + 1) → (∀ u ∈ l, ‖u‖ ≤ 1) →
      ∀ x, |Ds l U x| ≤ C * (Q⁻¹) ^ l.length * W S x) →
    ∀ hg : Good T ε G, (∀ y (hy : y ∈ ball (0 : Source n) T),
      Projectivization.mk ℂ (G y) (hg.2.1 y hy) = f y) →
    IntegrableOn (fun x => W S x * |projectiveDeficit f x|) (ball 0 T) →
    let M := K * (π * n * mass T S f)
    Bound (localized R (hat U (potentialError G))) (M + L / Q * (M + (Q⁻¹) ^ m * P)) := by
  intro T S U F L P hd hg hr hi M
  have hq := zero_lt_one.trans_le hQ
  have hU := regular n S (show 0 < T by unfold T; positivity)
  have hM : 0 ≤ M := mul_nonneg hK (mul_nonneg (by positivity) (mass_nonneg _ _ _))
  let PB := fun l => Bound (localized R (hat (Ds l U) (potentialError G)))
  refine WindowIteration.iterateWith (PBound := PB) m (fun h le => MeanAlgebra.weaken h le)
    (le_refl F) hQ hC (MeanStep.factor_nonneg n hK) hM (show 0 ≤ P by unfold P; positivity)
    ?_ ?_ ?_
  · intro l hl hu
    obtain ⟨hp,he⟩ := MeanPhysical.terminal (regular_Ds hU l) hg
      (by positivity : 0 ≤ C * (Q⁻¹) ^ l.length) (hd l hl hu) hS hε
    have ht : Bound (hat (Ds l U) (potentialError G))
        (C * (Q⁻¹) ^ l.length * (ε * (S ^ 2) ^ n)) := ⟨_,hp,rfl,he⟩
    exact MeanAlgebra.weaken (localize hk ht) (le_of_eq (by unfold P; ring))
  · intro l hl hu b h1 h2
    exact commute hR hk (regular_Ds hU l) hg hr hi
      (by positivity : 0 ≤ C * (Q⁻¹) ^ l.length) (hd l hl hu) b h1 h2
  · intro b h1 h2
    have hu (x : Source n) : |U x| ≤ 1 * W S x := by
      have hw : 0 ≤ W S x := (Real.exp_pos _).le
      rw [show U x = W S x * theta T x from rfl,
        abs_of_nonneg (mul_nonneg hw (theta_nonneg _ _)), one_mul]
      exact mul_le_of_le_one_right hw (theta_le_one _ _)
    have h := commute hR hk hU hg hr hi zero_le_one hu b h1 h2
    rw [one_mul] at h
    exact h

end
end SedenionicHopf.MeanIteration
