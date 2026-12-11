import SedenionicHopf.OuterTreeLevels
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Plancherel bounds for the angular tree of Lemma 20.18

A linear isometry on complex `L²` transports each block and each jump.
The estimates only require the overlap and half-plane identities almost
everywhere in frequency. All spatial sums use pointwise representatives.
-/

namespace SedenionicHopf.OuterTree

open MeasureTheory Filter Finset

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
local notation "L²" => Lp ℂ 2 μ

private theorem coe_sum (s : Finset ℕ) (a : ℕ → L²) :
    ⇑(∑ i ∈ s, a i) =ᵐ[μ] fun x => ∑ i ∈ s, a i x := by
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 μ)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i) (∑ k ∈ s, a k), ih] with x hx hx'
    exact hx.trans (congrArg (a i x + ·) hx')

private theorem integral_sq (u : L²) : (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def SameEnergy (μ : Measure X) (f g : X → ℝ) : Prop :=
  Integrable f μ ∧ Integrable g μ ∧ (∫ x, f x ∂μ) = ∫ x, g x ∂μ

private theorem same_sum {f g : ℕ → X → ℝ} (s : Finset ℕ)
    (h : ∀ i ∈ s, SameEnergy μ (f i) (g i)) :
    SameEnergy μ (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  have hf := fun i hi => (h i hi).1
  have hg := fun i hi => (h i hi).2.1
  refine ⟨integrable_finset_sum s hf, integrable_finset_sum s hg, ?_⟩
  rw [integral_finset_sum s hf, integral_finset_sum s hg]
  exact sum_congr rfl fun i hi => (h i hi).2.2

variable (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ)

private theorem same_sq (u : L²) {f g : X → ℂ}
    (hf : ⇑u =ᵐ[μ] f) (hg : ⇑(T u) =ᵐ[μ] g) :
    SameEnergy μ (fun x => ‖f x‖ ^ 2) (fun x => ‖g x‖ ^ 2) := by
  have aux (v : L²) (b : X → ℂ) (hb : ⇑v =ᵐ[μ] b) :
      Integrable (fun x => ‖b x‖ ^ 2) μ ∧ (∫ x, ‖b x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    refine ⟨((Lp.memLp v).ae_eq hb).norm.integrable_sq, ?_⟩
    refine (integral_congr_ae ?_).trans (integral_sq v)
    filter_upwards [hb] with x hx using congrArg (fun z => ‖z‖ ^ 2) hx.symm
  obtain ⟨hi, he⟩ := aux u f hf
  obtain ⟨hi', he'⟩ := aux (T u) g hg
  exact ⟨hi, hi', by rw [he, he', T.norm_map]⟩

private theorem same_block (s : Finset ℕ) (a : ℕ → L²) :
    SameEnergy μ (fun x => ‖∑ i ∈ s, a i x‖ ^ 2)
      (fun ξ => ‖∑ i ∈ s, T (a i) ξ‖ ^ 2) := by
  refine same_sq T _ (coe_sum s a) ?_
  rw [map_sum]
  exact coe_sum s (fun i => T (a i))

private theorem same_Fsq (m : ℕ) (a : ℕ → L²) :
    SameEnergy μ (fun x => Fsq m (fun i => a i x)) (fun ξ => Fsq m (fun i => T (a i) ξ)) := by
  unfold Fsq block
  refine same_sum _ fun j _ => same_sum _ fun k _ => ?_
  exact same_block T _ (fun i => a (k * 2 ^ j + i))

private theorem same_Ssq (m : ℕ) (w : ℕ → L²) :
    SameEnergy μ (fun x => Ssq m (fun i => w i x)) (fun ξ => Ssq m (fun i => T (w i) ξ)) := by
  unfold Ssq jump
  refine same_sum _ fun j _ => same_sum _ fun k _ => ?_
  refine same_sq T (w ((2 * k + 1) * 2 ^ j) - w (2 * k * 2 ^ j)) (Lp.coeFn_sub _ _) ?_
  rw [map_sub]
  exact Lp.coeFn_sub _ _

theorem integrable_Fsq (m : ℕ) (a : ℕ → L²) :
    Integrable (fun x => Fsq m (fun i => a i x)) μ :=
  (same_Fsq LinearIsometry.id m a).1

theorem integrable_Ssq (m : ℕ) (w : ℕ → L²) :
    Integrable (fun x => Ssq m (fun i => w i x)) μ :=
  (same_Ssq LinearIsometry.id m w).1

private theorem transfer {f g : X → ℝ} (he : SameEnergy μ f g)
    (s : Finset ℕ) (a : ℕ → L²) (C : ℝ)
    (h : ∀ᵐ ξ ∂μ, g ξ ≤ C * ∑ i ∈ s, ‖T (a i) ξ‖ ^ 2) :
    (∫ x, f x ∂μ) ≤ C * ∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2 ∂μ := by
  have hi (i : ℕ) (_ : i ∈ s) : Integrable (fun ξ => ‖T (a i) ξ‖ ^ 2) μ :=
    (Lp.memLp _).norm.integrable_sq
  rw [he.2.2]
  refine (integral_mono_ae he.2.1 ((integrable_finset_sum s hi).const_mul C) h).trans_eq ?_
  rw [integral_const_mul, integral_finset_sum s hi]
  simp_rw [integral_sq, T.norm_map]

/-- The root has no factor from the number of levels. -/
theorem integral_sum_le (m : ℕ) (a : ℕ → L²) {N : ℝ}
    (hN : ∀ᵐ ξ ∂μ, (((range (2 ^ m)).filter fun i => T (a i) ξ ≠ 0).card : ℝ) ≤ N) :
    (∫ x, ‖∑ i ∈ range (2 ^ m), a i x‖ ^ 2 ∂μ) ≤
      N * ∑ i ∈ range (2 ^ m), ∫ x, ‖a i x‖ ^ 2 ∂μ := by
  refine transfer T (same_block T _ a) _ a N ?_
  filter_upwards [hN] with ξ hξ
  simpa [block] using F_level_le (fun i => T (a i) ξ) hξ (le_refl m)

theorem integral_Fsq_le (m : ℕ) (a : ℕ → L²) {N : ℝ}
    (hN : ∀ᵐ ξ ∂μ, (((range (2 ^ m)).filter fun i => T (a i) ξ ≠ 0).card : ℝ) ≤ N) :
    (∫ x, Fsq m (fun i => a i x) ∂μ) ≤
      (m + 1 : ℝ) * N * ∑ i ∈ range (2 ^ m), ∫ x, ‖a i x‖ ^ 2 ∂μ := by
  refine transfer T (same_Fsq T m a) _ a _ ?_
  filter_upwards [hN] with ξ hξ using Fsq_le m (fun i => T (a i) ξ) hξ

/-- The transform of each projection is the indicated restriction of the same input. -/
theorem integral_Ssq_le (m : ℕ) (w : ℕ → L²) (H : L²)
    (p : ℕ → X → Prop) [∀ i ξ, Decidable (p i ξ)]
    (hp : ∀ᵐ ξ ∂μ, OneChange m (fun i => p i ξ))
    (hw : ∀ i ∈ range (2 ^ m), ∀ᵐ ξ ∂μ, T (w i) ξ = if p i ξ then T H ξ else 0) :
    (∫ x, Ssq m (fun i => w i x) ∂μ) ≤ m * ∫ x, ‖H x‖ ^ 2 ∂μ := by
  obtain ⟨_, hi, he⟩ := same_Ssq T m w
  have ht : Integrable (fun ξ => ‖T H ξ‖ ^ 2) μ := (Lp.memLp _).norm.integrable_sq
  rw [he]
  refine (integral_mono_ae hi (ht.const_mul (m : ℝ)) ?_).trans_eq ?_
  · have ha : ∀ᵐ ξ ∂μ, ∀ i ∈ range (2 ^ m), T (w i) ξ = if p i ξ then T H ξ else 0 :=
      (ae_ball_iff (range (2 ^ m)).countable_toSet).mpr hw
    filter_upwards [hp, ha] with ξ hξ hξ'
    refine Ssq_le m _ (T H ξ) (fun i => p i ξ) hξ ?_
    intro i hi'
    rw [hξ' i hi']
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  · rw [integral_const_mul, integral_sq, integral_sq, T.norm_map]

end

end SedenionicHopf.OuterTree
