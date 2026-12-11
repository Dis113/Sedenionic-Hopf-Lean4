import SedenionicHopf.SphereClip
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Subsequences of the projected heights in Theorem 20.19

All projections of the finite sample converge off a single null set along
one subsequence. The coefficients of the damped sum can then be chosen
pointwise, with no new exceptional set.
-/

namespace SedenionicHopf.SphereContinuity

open MeasureTheory EuclideanWirtinger Finset Filter OuterProjection SphereClip
open scoped Topology

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Simultaneous a.e. convergence for finitely many Fourier projections. -/
theorem subsequence (s : Finset ι) (θ : ι → E) {u : ℕ → L²} {f : L²}
    (ht : Tendsto u atTop (𝓝 f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, ∀ i ∈ s,
      Tendsto (fun k => project (θ i) (u (φ k)) x) atTop (𝓝 (project (θ i) f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    have hp : Tendsto (fun k => project (θ i) (u (φ k))) atTop (𝓝 (project (θ i) f)) :=
      ((project (θ i)).continuous.tendsto f).comp (ht.comp hφ.tendsto_atTop)
    obtain ⟨ψ,hψ,h'⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    filter_upwards [h,h'] with x hx hx'
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hx'
    · exact (hx j hj).comp hψ.tendsto_atTop

/-- The same subsequence works for every family of packet coefficients. -/
theorem damp_subsequence (s : Finset ι) (θ : ι → E) {u : ℕ → L²} {f : L²}
    (ht : Tendsto u atTop (𝓝 f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, ∀ a : ι → L²,
      Tendsto (fun k => damp s θ a (u (φ k)) x) atTop (𝓝 (damp s θ a f x)) := by
  obtain ⟨φ,hφ,h⟩ := subsequence s θ ht
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h] with x hx
  intro a
  unfold damp
  refine tendsto_finset_sum _ fun i hi => ?_
  exact tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.mul (hx i hi)))

end

end SedenionicHopf.SphereContinuity
