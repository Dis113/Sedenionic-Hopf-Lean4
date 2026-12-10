import SedenionicHopf.WindowPhysical
import SedenionicHopf.WindowMatrix

/-!
# A single commutation on a frequency band

The main term uses the full matrix norm with coefficient one. Only
the derivative terms are summed over the real coordinate directions.
Both lower bounds on the scalar multiplier are imposed on the band
where the L² comparison is made.
-/

namespace SedenionicHopf.WindowStep

open MeasureTheory Metric EuclideanWirtinger WindowSymbol WindowPhysical WindowNorm
open scoped Real FourierTransform ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {U v : Source n → ℝ} {T z M b : ℝ} {A : Set (Source n)}

/-- Weighted scalar transform in the same normalization as the Hessian. -/
def spectral (U v : Source n → ℝ) (ξ : Source n) : ℝ :=
  π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (↑(U x * v x) : ℂ)) ξ‖

/-- Cost of summing the first and second real coordinate derivatives
and contracting the resulting entrywise error bound. -/
def factor (n : ℕ) : ℝ := n * (2 * (n : ℝ) + (2 * (n : ℝ)) ^ 2)

theorem factor_nonneg (n : ℕ) : 0 ≤ factor n := by unfold factor; positivity

private abbrev Axis (n : ℕ) := Fin n × Bool

private def axis (i : Axis n) : Source n := if i.2 then Complex.I • e i.1 else e i.1

private theorem axis_norm (i : Axis n) : ‖axis i‖ ≤ 1 := by
  unfold axis
  split <;> simp [norm_smul, e]

private theorem axis_exists {u : Source n}
    (h : ∃ i : Fin n, u = e i ∨ u = Complex.I • e i) : ∃ i : Axis n, u = axis i := by
  obtain ⟨i,h|h⟩ := h
  · exact ⟨(i,false),h⟩
  · exact ⟨(i,true),h⟩

private def first (U : Source n → ℝ) (i : Axis n) (x : Source n) :=
  fderiv ℝ U x (axis i)

private def second (U : Source n → ℝ) (i : Axis n × Axis n) (x : Source n) :=
  fderiv ℝ (first U i.2) x (axis i.1)

private def amplitude (U v : Source n → ℝ) (ξ : Source n) : ℝ :=
  ‖𝓕 (fun x => (↑(U x * v x) : ℂ)) ξ‖

private theorem first_le (F : (Source n → ℝ) → ℝ) (hF : ∀ g, 0 ≤ F g)
    (u : Source n) (hu : ∃ i : Fin n, u = e i ∨ u = Complex.I • e i) :
    F (fun x => fderiv ℝ U x u) ≤ ∑ i, F (first U i) := by
  obtain ⟨i,rfl⟩ := axis_exists hu
  change F (first U i) ≤ _
  exact Finset.single_le_sum (f := fun j => F (first U j))
    (fun _ _ => hF _) (Finset.mem_univ i)

private theorem second_le (F : (Source n → ℝ) → ℝ) (hF : ∀ g, 0 ≤ F g)
    (u w : Source n) (hu : ∃ i : Fin n, u = e i ∨ u = Complex.I • e i)
    (hw : ∃ i : Fin n, w = e i ∨ w = Complex.I • e i) :
    F (fun x => fderiv ℝ (fun y => fderiv ℝ U y w) x u) ≤ ∑ i, F (second U i) := by
  obtain ⟨i,rfl⟩ := axis_exists hu
  obtain ⟨j,rfl⟩ := axis_exists hw
  change F (second U (i,j)) ≤ _
  exact Finset.single_le_sum (f := fun a => F (second U a))
    (fun _ _ => hF _) (Finset.mem_univ (i,j))

private theorem pointwise (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (ξ : Source n)
    (hl : 4 * π * ‖ξ‖ ≤ z * (π ^ 2 * ‖ξ‖ ^ 2) ∧ 1 ≤ z * (π ^ 2 * ‖ξ‖ ^ 2)) :
    spectral U v ξ ≤ matrix U v ξ + n * z *
      ((∑ i, spectral (first U i) v ξ) + ∑ i, spectral (second U i) v ξ) := by
  let P := ∑ i, amplitude (first U i) v ξ
  let R := ∑ i, amplitude (second U i) v ξ
  have hd' (f : Source n → ℝ) : 0 ≤ amplitude f v ξ := norm_nonneg _
  have hp : 0 ≤ P := Finset.sum_nonneg fun _ _ => hd' _
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => hd' _
  have h1 := first_le (U := U) (fun f => amplitude f v ξ) hd'
  have h2 := second_le (U := U) (fun f => amplitude f v ξ) hd'
  let H (i : Fin n × Fin n) := ‖𝓕 (entry U v i.1 i.2) ξ‖
  have ht : π ^ 2 * amplitude U v ξ * ‖ξ‖ ^ 2 ≤
      matrix U v ξ + n * (4 * π * ‖ξ‖ * P + R) := by
    apply WindowMatrix.aggregate ξ H (c := π ^ 2 * amplitude U v ξ)
      (e := 4 * π * ‖ξ‖ * P + R) (by positivity)
    intro j k
    rw [mul_right_comm _ (amplitude U v ξ), mul_right_comm _ (amplitude U v ξ), ← add_assoc]
    exact WindowSymbol.bound hU.1 hU.2.1 hU.2.2 hv j k ξ h1 h2
  have hd (f : Source n → ℝ) : spectral f v ξ = π ^ 2 * ‖ξ‖ ^ 2 * amplitude f v ξ := rfl
  simp only [hd, ← Finset.mul_sum]
  rw [mul_right_comm _ (‖ξ‖ ^ 2)]
  refine ht.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (n : ℝ), mul_add z]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [← mul_assoc z (π ^ 2 * ‖ξ‖ ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right hl.1 hp)
    (le_mul_of_one_le_left hr hl.2)

/-- Both derivative orders may be estimated by a common bound `b`.
The input restriction `hl` allows a gain on bands away from zero. -/
theorem step (hA : MeasurableSet A)
    (hU : ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧ tsupport U ⊆ ball 0 T)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : Source n) T)) (hz : 0 ≤ z)
    (hl : ∀ ξ ∈ A, 4 * π * ‖ξ‖ ≤ z * (π ^ 2 * ‖ξ‖ ^ 2) ∧ 1 ≤ z * (π ^ 2 * ‖ξ‖ ^ 2))
    (hm : Bound A (matrix U v) M)
    (h1 : ∀ u : Source n, ‖u‖ ≤ 1 → Bound A (spectral (fun x => fderiv ℝ U x u) v) b)
    (h2 : ∀ u w : Source n, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      Bound A (spectral (fun x => fderiv ℝ (fun y => fderiv ℝ U y w) x u) v) b) :
    Bound A (spectral U v) (M + factor n * z * b) := by
  have hb := WindowNorm.add
    (WindowNorm.sum (F := fun i => spectral (first U i) v) (fun i => h1 _ (axis_norm i)))
    (WindowNorm.sum (F := fun i => spectral (second U i) v)
      (fun i => h2 _ _ (axis_norm i.1) (axis_norm i.2)))
  have h := WindowNorm.add hm (scale (by positivity : 0 ≤ n * z) hb)
  obtain ⟨hc,hs⟩ := product_regular hU.1 hU.2.1 hU.2.2 hv
  have hf := (parseval hc hs).1
  refine weaken (dominate hA h ?_ (fun ξ => by unfold spectral; positivity)
    (fun ξ hξ => pointwise hU hv ξ (hl ξ hξ))) ?_
  · exact (continuous_const.mul (continuous_id.norm.pow 2)).mul hf.norm
  · simp only [Axis, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat, factor]
    exact le_of_eq (by ring)

end
end SedenionicHopf.WindowStep
