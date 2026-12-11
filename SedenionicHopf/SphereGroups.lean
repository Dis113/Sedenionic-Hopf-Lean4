import SedenionicHopf.Chapter20HopfDirections
import Mathlib.Algebra.Order.Chebyshev

/-!
# Packet groups at one spherical tree level in Theorem 20.19

A label selects the child containing a packet. The labels can be arbitrary,
and even a subcollection of the children satisfies the same estimate.
The cap overlap is charged in frequency space before the energies of the
disjoint groups are added. There is no cost depending on the number of
children or the depth of the tree.
-/

namespace SedenionicHopf.SphereGroups

open MeasureTheory Filter EuclideanWirtinger Finset Chapter20HopfDirections OuterProjectionFourier
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι β : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The square of the level function, with one term per selected child. -/
def Fsq [DecidableEq β] (s : Finset ι) (t : Finset β) (g : ι → β) (a : ι → ℂ) : ℝ :=
  ∑ k ∈ t, ‖∑ i ∈ s.filter (fun i => g i = k), a i‖ ^ 2

theorem Fsq_nonneg [DecidableEq β] (s : Finset ι) (t : Finset β) (g : ι → β)
    (a : ι → ℂ) : 0 ≤ Fsq s t g a :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem coe_sum (s : Finset ι) (a : ι → L²) :
    ⇑(∑ i ∈ s, a i) =ᵐ[volume] fun x => ∑ i ∈ s, a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure E))
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i) (∑ k ∈ s, a k), ih] with x hx hx'
    exact hx.trans (congrArg (a i x + ·) hx')

private theorem integral_sq (u : L²) : (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrable_block (b : Finset ι) (a : ι → L²) :
    Integrable (fun x => ‖∑ i ∈ b, a i x‖ ^ 2) :=
  ((Lp.memLp (∑ i ∈ b, a i)).ae_eq (coe_sum b a)).norm.integrable_sq

private theorem integral_block (b : Finset ι) (a : ι → L²) :
    (∫ x, ‖∑ i ∈ b, a i x‖ ^ 2) = ‖∑ i ∈ b, a i‖ ^ 2 := by
  refine (integral_congr_ae ?_).trans (integral_sq (∑ i ∈ b, a i))
  filter_upwards [coe_sum b a] with x hx using congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm

theorem integrable_Fsq [DecidableEq β] (s : Finset ι) (t : Finset β) (g : ι → β)
    (a : ι → L²) : Integrable (fun x => Fsq s t g (fun i => a i x)) := by
  unfold Fsq
  exact integrable_finset_sum t fun k _ => integrable_block (s.filter (fun i => g i = k)) a

private theorem active_bound (b : Finset ι) (z : ι → ℂ) {H : ℝ}
    (h : ((b.filter (fun i => z i ≠ 0)).card : ℝ) ≤ H) :
    ‖∑ i ∈ b, z i‖ ^ 2 ≤ H * ∑ i ∈ b, ‖z i‖ ^ 2 := by
  let u := b.filter (fun i => z i ≠ 0)
  have hu : u ⊆ b := filter_subset _ _
  have he : ∑ i ∈ u, z i = ∑ i ∈ b, z i := by
    refine sum_subset hu fun i hi hi' => ?_
    by_contra hne
    exact hi' (mem_filter.mpr ⟨hi, hne⟩)
  rw [← he]
  calc
    _ ≤ (∑ i ∈ u, ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (u.card : ℝ) * ∑ i ∈ u, ‖z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul h (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans h)

variable {N : ℕ} {R l j A H D V : ℝ} {s : Finset ι} {θ : ι → Source n} {m : ι → Source n → ℝ}
  {a : ι → Lp ℂ 2 (volume : Measure (Source n))} {f : Lp ℂ 2 (volume : Measure (Source n))}

/-- A single block, including the root, costs at most the cap multiplicity
times its own packet energy. The Fourier representatives only agree a.e. -/
theorem block (hc : Covered N R l j A H s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    {b : Finset ι} (hb : b ⊆ s) :
    (∫ x, ‖∑ i ∈ b, a i x‖ ^ 2) ≤ H * ∑ i ∈ b, ∫ x, ‖a i x‖ ^ 2 := by
  obtain ⟨_,_,_,hsup,_,_,_,hover,_⟩ := hc
  have hi (i : ι) (_ : i ∈ b) : Integrable (fun ξ => ‖fourier (a i) ξ‖ ^ 2) :=
    (Lp.memLp _).norm.integrable_sq
  have he : (∫ x, ‖∑ i ∈ b, a i x‖ ^ 2) = ∫ ξ, ‖∑ i ∈ b, fourier (a i) ξ‖ ^ 2 := by
    rw [integral_block b a, integral_block b (fun i => fourier (a i)),
      ← map_sum, fourier.norm_map]
  rw [he]
  refine (integral_mono_ae (integrable_block b (fun i => fourier (a i)))
    ((integrable_finset_sum b hi).const_mul H) ?_).trans_eq ?_
  · filter_upwards [(ae_ball_iff s.countable_toSet).mpr ha] with ξ hξ
    obtain ⟨u,hu,hcard⟩ := hover ξ
    refine active_bound b (fun i => fourier (a i) ξ) ((Nat.cast_le.mpr (card_le_card ?_)).trans hcard)
    intro i hi'
    obtain ⟨hi',hne⟩ := mem_filter.mp hi'
    refine (hu i).mpr ⟨hb hi', hsup i (hb hi') ξ ?_⟩
    intro hz
    apply hne
    simp [hξ i (hb hi'), hz]
  · rw [integral_const_mul, integral_finset_sum b hi]
    simp_rw [integral_sq, fourier.norm_map]

/-- The first tree inequality of 20.19 for arbitrary disjoint groups.
The selected labels need not exhaust the image of the labelling. -/
theorem grouped [DecidableEq β] (hH : 0 ≤ H) (hc : Covered N R l j A H s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (he : (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ D * V) (t : Finset β) (g : ι → β) :
    (∫ x, Fsq s t g (fun i => a i x)) ≤ H * (D * V) := by
  unfold Fsq
  rw [integral_finset_sum t (fun k _ => integrable_block (s.filter (fun i => g i = k)) a)]
  refine (sum_le_sum fun k _ => block hc ha (filter_subset (fun i => g i = k) s)).trans ?_
  rw [← mul_sum, Finset.sum_fiberwise_eq_sum_filter s t g]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ he) hH
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    integral_nonneg fun _ => sq_nonneg _

end

end SedenionicHopf.SphereGroups
