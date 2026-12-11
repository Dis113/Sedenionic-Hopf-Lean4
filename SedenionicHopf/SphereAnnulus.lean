import SedenionicHopf.SphereBand
import SedenionicHopf.SphereCompare
import SedenionicHopf.SphereTransverse
import SedenionicHopf.SphereRow
import SedenionicHopf.SphereRemove
import SedenionicHopf.SphereBalance

/-!
# Removing the damping in Theorem 20.19

Use the same packets and threshold for the logarithm, the projection
and the spectral localization. All constants are independent of the
number of occupied cells and of the individual band.
-/

namespace SedenionicHopf.SphereAnnulus

open MeasureTheory EuclideanWirtinger SphereWindow SphereBand OuterProjection
open OuterBudget (Bound)
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- A single integrable majorant of the correction energy in y. Each
row uses the actual projected logarithm, for any choice of representatives. -/
theorem correction {R L C A J : ℝ} {D : ℕ} {s : Finset ι} {θ : ι → E} {χ : E → ℝ}
    {a : ι → L²} {f : L²} {F : E → L²}
    (hR : 1 ≤ R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^Tube.order n * χ z ^ 2 ≤ L)
    (ha : ∀ i ∈ s, ∀ᵐ x, ‖a i x‖^2 ≤ C * TubeStability.average R (a i) (θ i) x)
    (hF : ∀ y, ∀ᵐ x, F y x = (SphereLog.H D R A f (y,x) : ℂ))
    (hb : Bound (plane n R) (SphereWeighted.weighted_log (Tube.order n) D R A f
      (fun x => ∑ i ∈ s, TubeStability.average R (a i) (θ i) x)) J) :
    ∃ Z : E → ℝ, Bound (gamma n R) Z ((C*L)*J) ∧
      ∀ᵐ y ∂gamma n R, Bound volume (SpherePair.costEnergy s (fun x => χ (scaled R y x))
        a (fun i => project (θ i) (F y))) (Z y) := by
  refine ⟨_, OuterBudget.scale (mul_nonneg hC hL) (SphereWindow.average hb), ?_⟩
  filter_upwards [SphereBudget.rows hb] with y hy
  apply SphereRow.sum_bound hR (mul_nonneg hC hL) hy
  intro i hi hj
  exact SphereCompare.packet hR (hθ i hi) hC hm hχ (ha i hi) (hF y)
    (fun hp hp0 hk ht => SphereTransverse.contract (hθ i hi) (F y) hp hp0 hk ht) hj

/-- Both costs at an arbitrary positive threshold. The square root of
the weighted bound gives the fourth root in the correction term. -/
theorem undamped {R L C A J T D V ε c : ℝ} {s : Finset ι} {θ : ι → E} {χ : E → ℝ}
    {a : ι → L²} {f : L²}
    (hR : 1 ≤ R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hm : Measurable χ) (hi : Integrable fun z => χ z ^ 2) (hn : (∫ z, χ z ^ 2) = 1)
    (hχ : ∀ z, (1+‖z‖)^Tube.order n * χ z ^ 2 ≤ L)
    (ha : ∀ i ∈ s, ∀ᵐ x, ‖a i x‖^2 ≤ C * TubeStability.average R (a i) (θ i) x)
    (he : Estimates χ R V ε T J s θ a f) (hl : SphereRestriction.Localized χ R c (D*V) s θ a f)
    (hA : 0 < A) :
    ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ ≤ T * V * Real.sqrt (R^(2*n-2) * A * ε) +
      2 * (Real.sqrt (D*V) * Real.sqrt ((C*L*J) * V * Real.sqrt (R^(2*n-2) * ε / A))) := by
  obtain ⟨F,_,hF,ht,hb⟩ := he A hA
  obtain ⟨Z,hz,hv⟩ := correction hR hL hC hθ hm hχ ha hF hb
  have h := SphereRemove.pairing (zero_lt_one.trans_le hR) hm hi hn hθ hF ht hl hz hv
  rwa [← mul_assoc (C*L),← mul_assoc (C*L)] at h

/-- The normalized cubic-root bound on the original pairing. -/
theorem estimate {R L C J T D V ε c : ℝ} {s : Finset ι} {θ : ι → E} {χ : E → ℝ}
    {a : ι → L²} {f : L²}
    (hR : 1 ≤ R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hm : Measurable χ) (hi : Integrable fun z => χ z ^ 2) (hn : (∫ z, χ z ^ 2) = 1)
    (hχ : ∀ z, (1+‖z‖)^Tube.order n * χ z ^ 2 ≤ L)
    (ha : ∀ i ∈ s, ∀ᵐ x, ‖a i x‖^2 ≤ C * TubeStability.average R (a i) (θ i) x)
    (he : Estimates χ R V ε T J s θ a f) (hl : SphereRestriction.Localized χ R c (D*V) s θ a f)
    (hV : 0 < V) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hε : 0 ≤ ε) :
    ‖∫ x, f x * conj (∑ i ∈ s, a i x)‖ / V ≤
      (T + 2 * (Real.sqrt D * Real.sqrt (C*L*J))) * (R^(2*n-2) * ε) ^ (1/3:ℝ) :=
  SphereBalance.optimize (pow_nonneg (zero_le_one.trans hR) _) hε hV hD
    (mul_nonneg (mul_nonneg hC hL) hJ)
    (fun _ hA => undamped hR hL hC hθ hm hi hn hχ ha he hl hA)

end
end SedenionicHopf.SphereAnnulus
