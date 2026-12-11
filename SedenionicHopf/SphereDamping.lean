import SedenionicHopf.SphereGroups
import SedenionicHopf.OuterTree

/-!
# Damping across one spherical tree level in Theorem 20.19

Each packet is labelled by its child, whose two multipliers correspond
to the chosen child and parent directions. Regroup before taking norms
so that the packet factor in Cauchy–Schwarz is precisely the one from
`SphereGroups.grouped`.
-/

namespace SedenionicHopf.SphereDamping

open Finset

noncomputable section

variable {ι β : Type} [DecidableEq β]

/-- Exact regrouping for a multiplier constant on the fibres of the label map. -/
theorem regroup (s : Finset ι) (t : Finset β) (g : ι → β) (a : ι → ℂ) (D : β → ℂ)
    (hg : ∀ i ∈ s, g i ∈ t) :
    (∑ i ∈ s, a i * D (g i)) =
      ∑ k ∈ t, (∑ i ∈ s.filter (fun i => g i = k), a i) * D k := by
  rw [← sum_fiberwise_of_maps_to hg (fun i => a i * D (g i))]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- The damping factor survives the difference between the two levels.
No assumption on the number of children of an individual parent is needed. -/
theorem damped (s : Finset ι) (t : Finset β) (g : ι → β) (a : ι → ℂ) (u v : β → ℂ)
    {H : ℝ} (hg : ∀ i ∈ s, g i ∈ t)
    (hu : ∀ k ∈ t, (u k).re = H / 2) (hv : ∀ k ∈ t, (v k).re = H / 2) :
    ‖(∑ i ∈ s, a i * Complex.exp (-2 * u (g i))) -
      (∑ i ∈ s, a i * Complex.exp (-2 * v (g i)))‖ ≤
      2 * Real.exp (-H) * Real.sqrt (SphereGroups.Fsq s t g a) *
        Real.sqrt (∑ k ∈ t, ‖u k - v k‖ ^ 2) := by
  let b (k : β) := ∑ i ∈ s.filter (fun i => g i = k), a i
  rw [regroup s t g a (fun k => Complex.exp (-2 * u k)) hg,
    regroup s t g a (fun k => Complex.exp (-2 * v k)) hg, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ t, 2 * Real.exp (-H) * (‖b k‖ * ‖u k - v k‖) := by
      refine sum_le_sum fun k hk => ?_
      rw [← mul_sub, norm_mul, mul_left_comm (2 * Real.exp (-H))]
      exact mul_le_mul_of_nonneg_left (OuterTree.exp_sub (hu k hk) (hv k hk)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc (2 * Real.exp (-H))]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt t (fun k => ‖b k‖) (fun k => ‖u k - v k‖))
        (by positivity)

end

end SedenionicHopf.SphereDamping
