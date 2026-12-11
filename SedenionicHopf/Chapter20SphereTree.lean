import SedenionicHopf.SphereTree
import SedenionicHopf.HopfDirections

/-!
# Spherical damping in Theorem 20.19, version 4.17, p. 292

The inputs to `level` are the unit directions, the regular cover, the
multiplier identities and the first packet energy estimate in
`Chapter20ShiftedTubes.hopfpack39`. The second tube estimate is available
for the subsequent removal of damping. Here the input to the projections
can be any real L² function, with the translation parameter held fixed.
-/

namespace SedenionicHopf.Chapter20SphereTree

open EuclideanWirtinger MeasureTheory Finset SphereTree SphereLevel
  OuterProjectionFourier OuterProjection Chapter20HopfDirections HopfDirections

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Both square functions on the same occupied children at the same mesh.
The factor h^(2-m) is written (1/h)^(2n-2) for h = 2d. -/
theorem level (hn : 2 ≤ n) {s : Finset ι} {θ : ι → E}
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1) {N : ℕ} {R l j A P D V : ℝ} {m : ι → E → ℝ}
    {a : ι → L²} {f : L²} (hP : 0 ≤ P) (hc : Covered N R l j A P s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (he : (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ D * V)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2) (H : L²) :
    Integrable (fun x => Fsq s θ d (fun i => a i x)) ∧
    Integrable (Ssq s θ d H) ∧
    (∫ x, Fsq s θ d (fun i => a i x)) ≤ P * (D * V) ∧
    (∫ x, Ssq s θ d H x) ≤ cost n * (1/(2*d))^(2*n-2) * ∫ x, ‖H x‖ ^ 2 :=
  ⟨SphereGroups.integrable_Fsq s (cells s θ d) (label θ d) a,
    integrable_Ssq s θ d H, SphereGroups.grouped hP hc ha he _ _, square hn hθ hd hd' H⟩

/-- The growth from one scale to the next is at least two for n ≥ 2.
Consequently the parent weights sum to at most the finest child weight. -/
theorem sum_weights (hn : 2 ≤ n) (L : ℕ) :
    (∑ j ∈ range L, (1 / mesh j)^(n-1)) ≤ (1 / mesh L)^(n-1) := by
  induction L with
  | zero => simp [mesh]
  | succ L ih =>
    have hm := mesh_pos L
    have hr : 1 / mesh (L+1) = 2 * (1 / mesh L) := by
      rw [← twice_mesh L]
      have hp := mesh_pos (L+1)
      field_simp
    rw [sum_range_succ, hr, mul_pow]
    refine (add_le_add ih le_rfl).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega : n-1 ≠ 0)) (by positivity)

/-- Choose one depth for the entire sample, uniformly in the input and
the packet coefficients. This is the undivided root plus the sum over edges. -/
theorem sampled (hn : 2 ≤ n) {R K : ℝ} (hR : 1 ≤ R) {s : Finset E} {t : Finset ℂ}
    (hs : Sample R K s t) :
    let p := s ×ˢ t
    let θ := fun i : E × ℂ => i.2 • i.1
    ∃ L : ℕ, ((2*n : ℕ) : ℝ) * mesh L < 1/R ∧
      (∑ j ∈ range L, (1 / mesh j)^(n-1)) ≤ (2 * ((2*n : ℕ) : ℝ) * R)^(n-1) ∧
      ∀ {H : L²} {b : E → ℝ}, (∀ᵐ x, H x = (b x : ℂ)) →
      ∀ᵐ x, ∀ a : E × ℂ → ℂ, ‖∑ i ∈ p, a i * Complex.exp (-2 * project (θ i) H x)‖ ≤
        ‖∑ i ∈ p, a i‖ * Real.exp (-b x) +
        ∑ j ∈ range L, 2 * Real.exp (-b x) * Real.sqrt (Fsq p θ (mesh (j+1)) a) *
          Real.sqrt (Ssq p θ (mesh (j+1)) H x) := by
  intro p θ
  obtain ⟨L,hl,hu⟩ := depth hn hR
  obtain ⟨_,_,_,_,_,_,_,_,hθ,hsep,_⟩ := hs
  have hp := mesh_pos L
  refine ⟨L, hl, (sum_weights hn L).trans (pow_le_pow_left₀ (by positivity) hu _), ?_⟩
  intro H b hb
  exact SphereTree.damped (θ := θ) hθ hb hsep hl

end

end SedenionicHopf.Chapter20SphereTree
