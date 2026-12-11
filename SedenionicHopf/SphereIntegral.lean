import SedenionicHopf.SphereBudget
import SedenionicHopf.SpherePairing

/-!
# Absolute and complex iterated integrals for the spherical damped test

The cost function controls each row almost everywhere. Continuity in
the center makes it possible to integrate the actual rows. In particular,
the double integral of the absolute value has the claimed bound.
-/

namespace SedenionicHopf.SphereIntegral

open MeasureTheory EuclideanWirtinger SphereWindow SphereClip SpherePairing
  SphereLog SphereScale SphereTree OuterProjectionFourier Chapter20HopfDirections
open OuterBudget (Bound)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n N D : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The order is integration in x first, then averaging in y. -/
def Averaged (R : ℝ) (T : E → E → ℂ) (K : ℝ) : Prop :=
  (∀ y, Integrable (T y)) ∧
  Bound (gamma n R) (fun y => ∫ x, ‖T y x‖) K ∧
  Integrable (fun y => ∫ x, T y x) (gamma n R) ∧
  ‖∫ y, (∫ x, T y x) ∂gamma n R‖ ≤ K

variable {R A C : ℝ} {s : Finset ι} {θ : ι → Source n} {χ : Source n → ℝ}
  {f : Lp ℂ 2 (volume : Measure (Source n))}
  {a : ι → Lp ℂ 2 (volume : Measure (Source n))}
  {F : Source n → Lp ℂ 2 (volume : Measure (Source n))}

/-- Pass from an integrable bound on the absolute rows to both iterated integrals. -/
theorem integrate (hR : 0 < R) (hA : 0 < A) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hm : Continuous χ) (hχ : ∀ z, χ z^2 ≤ C)
    (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ))
    {Z : E → ℝ} {K : ℝ} (hz : Bound (gamma n R) Z K)
    (hrow : ∀ᵐ y ∂gamma n R, (∫ x, ‖term R χ f s θ a F y x‖) ≤ Z y) :
    Averaged R (term R χ f s θ a F) K := by
  let T := term R χ f s θ a F
  have hn (y : E) : 0 ≤ ∫ x, ‖T y x‖ := integral_nonneg fun _ => norm_nonneg _
  have hr := continuous_row hR hA hθ hm hχ hF a (show Continuous (fun z : ℂ => ‖z‖) from continuous_norm)
    (fun z => Real.norm_of_nonneg (norm_nonneg z))
  have hc := continuous_row hR hA hθ hm hχ hF a (show Continuous (fun z : ℂ => z) from continuous_id) (fun _ => rfl)
  have hi : Integrable (fun y => ∫ x, ‖T y x‖) (gamma n R) := by
    refine hz.1.mono' hr.aestronglyMeasurable ?_
    filter_upwards [hrow] with y hy
    rwa [Real.norm_of_nonneg (hn y)]
  have hb := (integral_mono_ae hi hz.1 hrow).trans hz.2.2
  have hl (y : E) : ‖∫ x, T y x‖ ≤ ∫ x, ‖T y x‖ := norm_integral_le_integral_norm _
  have ht : Integrable (fun y => ∫ x, T y x) (gamma n R) :=
    hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hl)
  exact ⟨integrable_term hθ hm hχ hF a, ⟨hi,hn,hb⟩, ht,
    (norm_integral_le_integral_norm _).trans ((integral_mono ht.norm hi hl).trans hb)⟩

/-- Convert the unnormalized L¹ input into the budget of the logarithmic height. -/
theorem input (hA : 0 < A) (hf : Integrable f) {V ε : ℝ} (hε : (∫ x, ‖f x‖) ≤ V * ε) :
    Bound volume (fun x => ‖f x‖ / A) (V * ε / A) := by
  exact ⟨hf.norm.div_const _, fun x => div_nonneg (norm_nonneg _) hA.le,
    (integral_div _ _).trans_le (div_le_div_of_nonneg_right hε hA.le)⟩

/-- The damped term of Theorem 20.19 on any separated family satisfying
the actual cap overlap, multiplier and packet energy hypotheses. -/
theorem damped (hn : 2 ≤ n) (hD : 4*n ≤ D) (hR : 1 ≤ R) (hA : 0 < A)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    {l j B P U V ε : ℝ} {m : ι → E → ℝ}
    (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V) (hε : 0 ≤ ε)
    (hc : Covered N R l j B P s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (he : (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ U * V)
    (hf : Integrable f) (h1 : (∫ x, ‖f x‖) ≤ V * ε)
    (hC : 0 ≤ C) (hm : Continuous χ) (hχ : ∀ z, (1+‖z‖)^(D+4*n) * χ z ^ 2 ≤ C)
    (hF : ∀ y, ∀ᵐ x, F y x = (H D R A f (y,x) : ℂ)) :
    Averaged R (term R χ f s θ a F)
      (coeff n C P U * V * Real.sqrt (R^(2*n-2) * A * ε)) := by
  obtain ⟨L, hl, hu⟩ := depth hn hR
  have hw := (Chapter20SphereTree.sum_weights hn L).trans
    (pow_le_pow_left₀ (by have := mesh_pos L; positivity) hu _)
  have hr := zero_lt_one.trans_le hR
  have hχ' (z : E) : χ z^2 ≤ C :=
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg z)))).trans (hχ z)
  obtain ⟨ht,hj⟩ := SphereBudget.packets hP hc ha he
  obtain ⟨hz,hy⟩ := SphereBudget.clipped hn hD hr hA hθ hsep hl
    (Lp.stronglyMeasurable f).measurable (input hA hf h1) ht hj hC hm.measurable hχ
  have hk := SphereScale.bound hC hP hU hV hR hA hε hw
  refine integrate hr hA hθ hm hχ' hF
    (Z := SphereBudget.cost D L R A C f s θ a) ⟨hz.1,hz.2.1,hz.2.2.trans hk⟩ ?_
  filter_upwards [hy] with y hy'
  simp_rw [norm_term]
  exact (hy' (F y) (hF y)).2.2

end
end SedenionicHopf.SphereIntegral
