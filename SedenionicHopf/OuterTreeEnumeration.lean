import SedenionicHopf.OuterTreeSector
import Mathlib.Data.Finset.Sort

/-!
# Ordered sector enumeration and padding in Lemma 20.18

Enumeration preserves the initial set of indices bijectively. The direction
at the final index is repeated for the rest of the tree, while the packet
values on the additional leaves are zero.
-/

namespace SedenionicHopf.OuterTree

open Finset EuclideanWirtinger Packet
open scoped RealInnerProductSpace

noncomputable section

variable {ι : Type*} {s : Finset ι} {e : ℕ → ι}

def Padded (s : Finset ι) (e : ℕ → ι) : Prop :=
  (∀ i, e i ∈ s) ∧ Set.BijOn e ↑(range s.card) ↑s ∧
    ∀ i, s.card ≤ i → e i = e (s.card - 1)

def pad {E : Type*} [Zero E] (n : ℕ) (e : ℕ → ι) (f : ι → E) (i : ℕ) : E :=
  if i < n then f (e i) else 0

theorem pad_sum {E : Type*} [AddCommMonoid E] (he : Padded s e) (f : ι → E) :
    ∑ i ∈ range (2 ^ Nat.clog 2 s.card), pad s.card e f i = ∑ i ∈ s, f i := by
  have h : range s.card ⊆ range (2 ^ Nat.clog 2 s.card) :=
    range_mono (Nat.le_pow_clog (by decide) s.card)
  rw [← sum_subset h (fun i _ hi => show pad s.card e f i = 0 from
    if_neg (mt mem_range.mpr hi))]
  exact sum_nbij e (fun i _ => he.1 i) he.2.1.injOn he.2.1.surjOn
    (fun _ hi => if_pos (mem_range.mp hi))

/-- A separate weight or multiplier may depend on the repeated direction. -/
theorem pad_sum_apply {E F : Type*} [Zero E] [AddCommMonoid F] (he : Padded s e)
    (f : ι → E) (g : ι → E → F) (hg : ∀ j ∈ s, g j 0 = 0) :
    ∑ i ∈ range (2 ^ Nat.clog 2 s.card), g (e i) (pad s.card e f i) =
      ∑ j ∈ s, g j (f j) := by
  rw [← pad_sum he (fun j => g j (f j))]
  refine sum_congr rfl fun i _ => ?_
  unfold pad
  split
  · rfl
  · exact hg _ (he.1 i)

private theorem ordered (hs : s.Nonempty) (f : ι → ℝ) (hf : Set.InjOn f ↑s) :
    ∃ e : ℕ → ι, Padded s e ∧ Monotone (fun i => f (e i)) := by
  classical
  let t := s.image f
  have ht : t.card = s.card := card_image_of_injOn hf
  have hp := card_pos.mpr hs
  let k : ℕ → Fin s.card := fun i => ⟨min i (s.card - 1), by omega⟩
  have h (i : Fin s.card) : ∃ j ∈ s, f j = t.orderEmbOfFin ht i :=
    mem_image.mp (t.orderEmbOfFin_mem ht i)
  choose g hg hg' using h
  let e (i : ℕ) := g (k i)
  have hm : Set.MapsTo e ↑(range s.card) ↑s := fun i _ => hg (k i)
  have hi : Set.InjOn e ↑(range s.card) := by
    intro i hi j hj he
    have he' : k i = k j := (t.orderEmbOfFin ht).injective
      ((hg' _).symm.trans ((congrArg f he).trans (hg' _)))
    have hval : min i (s.card - 1) = min j (s.card - 1) := congrArg Fin.val he'
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  refine ⟨e, ⟨fun i => hg (k i), ⟨hm, hi, surjOn_of_injOn_of_card_le _ hm hi (by simp)⟩, ?_⟩, ?_⟩
  · intro i h
    exact congrArg g (show k i = k (s.card - 1) from Fin.ext (by simp [k, min_eq_right
      (show s.card - 1 ≤ i by omega)]))
  · intro i j hij
    change f (g (k i)) ≤ f (g (k j))
    rw [hg', hg']
    exact (t.orderEmbOfFin ht).monotone (show k i ≤ k j from min_le_min_right _ hij)

private theorem slope_count {n : ℕ} {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hn : 0 < n)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 2)
    (hd : ∀ i, i + 1 < n → c / R ≤ 2 * (f (i + 1) - f i)) :
    (n : ℝ) ≤ (1 + 8 / c) * R := by
  have h := sum_le_sum (s := range (n - 1)) (fun i hi => hd i (by
    have := mem_range.mp hi
    omega))
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub,
    Nat.cast_sub hn, Nat.cast_one] at h
  have h' : ((n : ℝ) - 1) * (c / R) ≤ 8 := by
    linarith only [h, (abs_le.mp (hf 0)).1, (abs_le.mp (hf (n - 1))).2]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < R)] at h'
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hc]
  nlinarith only [h', mul_le_mul_of_nonneg_right hR hc.le]

/-- A nonempty narrow sector admits a padded order with a logarithmic number
of levels, and every open half-plane changes its indicator at most once. -/
theorem enumerate {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hs : s.Nonempty)
    (θ : ι → Source 1) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ‖θ i - θ j‖ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c / R ≤ ‖θ i - θ j‖) :
    ∃ e : ℕ → ι, Padded s e ∧ (s.card : ℝ) ≤ (1 + 8 / c) * R ∧
      (Nat.clog 2 s.card : ℝ) + 1 ≤ levelCost (1 + 8 / c) * Real.log (2 * R) ∧
      ∀ ξ : Source 1, OneChange (Nat.clog 2 s.card) (fun i => 0 < ⟪ξ, θ (e i)⟫) := by
  obtain ⟨a, ha⟩ := (show s.Nonempty from hs)
  let f (i : ι) := slope (θ a) (θ i)
  have h (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      c / R ≤ 2 * |f i - f j| :=
    (hsep i hi j hj hij).trans (sub_le_slope (hθ a ha) (hθ i hi) (hθ j hj)
      (hd i hi a ha) (hd j hj a ha))
  have hinj : Set.InjOn f ↑s := by
    intro i hi j hj he
    by_contra hne
    have h' := h i hi j hj hne
    rw [he, sub_self, abs_zero, mul_zero] at h'
    exact not_le_of_gt (div_pos hc (zero_lt_one.trans_le hR)) h'
  obtain ⟨e, he, ho⟩ := ordered hs f hinj
  have hn : (s.card : ℝ) ≤ (1 + 8 / c) * R := by
    refine slope_count hc hR (card_pos.mpr hs) (fun i => f (e i))
      (fun i => abs_slope_le (hθ a ha) (hθ _ (he.1 i)) (hd _ (he.1 i) a ha)) ?_
    intro i hi
    have hne : e (i + 1) ≠ e i := by
      intro heq
      exact Nat.succ_ne_self i
        (he.2.1.injOn (mem_range.mpr hi) (mem_range.mpr (by omega)) heq)
    have h' := h _ (he.1 (i + 1)) _ (he.1 i) hne
    rw [abs_of_nonneg (sub_nonneg.mpr (ho (Nat.le_succ i)))] at h'
    exact h'
  refine ⟨e, he, hn, levels_le (by simp; positivity) hR hn, ?_⟩
  exact oneChange_sector (fun i => θ (e i)) (hθ a ha) (fun i _ => hθ _ (he.1 i))
    (fun i _ => hd _ (he.1 i) a ha) (ho.monotoneOn _)

end

end SedenionicHopf.OuterTree
