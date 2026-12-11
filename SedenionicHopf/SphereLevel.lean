import SedenionicHopf.SphereGrid
import SedenionicHopf.SphereCrossing
import SedenionicHopf.SphereProjection

/-!
# The projection estimate on the occupied spherical cells of 20.19

Use a single choice of representative at each mesh, also when that mesh
appears as the parent of the next level. The empty family needs no
distinguished index. The parent side length in the manuscript is h = 2d.
-/

namespace SedenionicHopf.SphereLevel

open EuclideanWirtinger SphereGrid MeasureTheory Finset OuterProjection
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "Key" => Fin (2*n) → ℤ

def axes (n : ℕ) : OrthonormalBasis (Fin (2*n)) ℝ (Source n) :=
  (stdOrthonormalBasis ℝ (Source n)).reindex (finCongr (BargmannInput.dim n))

def label (θ : ι → E) (d : ℝ) (i : ι) : Key := cell (axes n) d (θ i)

def cells (s : Finset ι) (θ : ι → E) (d : ℝ) : Finset (Key) :=
  s.image (label θ d)

theorem occupied {s : Finset ι} {i : ι} (hi : i ∈ s) (θ : ι → E) (d : ℝ) :
    label θ d i ∈ cells s θ d := mem_image_of_mem _ hi

def rep (s : Finset ι) (θ : ι → E) (d : ℝ) (k : Key) : E :=
  if h : k ∈ cells s θ d then θ (Classical.choose (mem_image.mp h)) else 0

variable {s : Finset ι} {θ : ι → Source n} {d : ℝ} {k : Fin (2*n) → ℤ}

theorem rep_spec (hk : k ∈ cells s θ d) :
    ∃ i ∈ s, label θ d i = k ∧ θ i = rep s θ d k := by
  unfold rep
  rw [dif_pos hk]
  have hi := Classical.choose_spec (mem_image.mp hk)
  exact ⟨_, hi.1, hi.2, rfl⟩

theorem rep_cell (hk : k ∈ cells s θ d) : cell (axes n) d (rep s θ d k) = k := by
  obtain ⟨i,_,hi,he⟩ := rep_spec hk
  rw [← he]
  exact hi

theorem rep_unit (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hk : k ∈ cells s θ d) :
    ‖rep s θ d k‖ = 1 := by
  obtain ⟨i,hi,_,he⟩ := rep_spec hk
  rw [← he, hθ i hi]

theorem parent_label (θ : ι → E) (hd : 0 < d) (i : ι) :
    parent (label θ d i) = label θ (2*d) i := parent_cell (axes n) hd (θ i)

theorem occupied_parent (hd : 0 < d) (hk : k ∈ cells s θ d) :
    parent k ∈ cells s θ (2*d) := by
  obtain ⟨i,hi,hk',_⟩ := rep_spec hk
  rw [← hk', parent_label θ hd]
  exact occupied hi θ _

/-- Separation at the sample scale certifies that the last cell is a singleton. -/
theorem leaf {ρ : ℝ} (hd : 0 < d) (hsmall : ((2*n : ℕ) : ℝ) * d < ρ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ ≤ ‖θ i - θ j‖)
    {i : ι} (hi : i ∈ s) : rep s θ d (label θ d i) = θ i := by
  obtain ⟨j,hj,hc,he⟩ := rep_spec (occupied hi θ d)
  have heq : j = i := by
    by_contra h
    exact (not_le.mpr hsmall) ((hsep j hj i hi h).trans (close hd hc))
  exact he.symm.trans (congrArg θ heq)

def cost (n : ℕ) : ℝ :=
  (Fintype.card (Fin (2*n) → Bool) : ℝ) *
    (12^(2*n) * (4+4*(4*((2*n : ℕ) : ℝ)))^(2*n)) * 4^(2*n-2)

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity

/-- At each nonzero frequency only O((1/h)^(2n-2)) occupied edges jump.
The separation scale d/2 works up to and including the root edge. -/
theorem crossings (hn : 2 ≤ n) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hd : 0 < d) (hd' : d ≤ 2) (ξ : E) (hξ : ξ ≠ 0) :
    (((cells s θ d).filter fun k =>
      ¬ (0 < ⟪ξ, rep s θ d k⟫ ↔ 0 < ⟪ξ, rep s θ (2*d) (parent k)⟫)).card : ℝ) ≤
      cost n * (1/(2*d))^(2*n-2) := by
  have hc : ∀ k ∈ cells s θ d,
      ‖rep s θ d k - rep s θ (2*d) (parent k)‖ ≤ 4*((2*n : ℕ) : ℝ) * (d/2) := by
    intro k hk
    have he : cell (axes n) (2*d) (rep s θ d k) =
        cell (axes n) (2*d) (rep s θ (2*d) (parent k)) := by
      rw [rep_cell (occupied_parent hd hk), ← parent_cell (axes n) hd, rep_cell hk]
    exact (close (by positivity) he).trans_eq (by ring)
  have hs : ∀ k ∈ cells s θ d, ∀ l ∈ cells s θ d, k ≠ l → color k = color l →
      d/2 ≤ ‖rep s θ d k - rep s θ d l‖ := by
    intro k hk l hl hne he
    refine (half_le_self hd.le).trans (separated (e := axes n) hd ?_ ?_)
    · rwa [rep_cell hk, rep_cell hl]
    · rwa [rep_cell hk, rep_cell hl]
  refine (SphereCrossing.count hn (by positivity) (by positivity) (by linarith)
    (fun _ hk => rep_unit hθ hk) hc color hs ξ hξ).trans_eq ?_
  rw [show 1/(d/2) = 4 * (1/(2*d)) by field_simp; ring, mul_pow]
  unfold cost
  simp only [mul_assoc]

def Ssq (s : Finset ι) (θ : ι → E) (d : ℝ) (H : L²) (x : E) : ℝ :=
  ∑ k ∈ cells s θ d,
    ‖project (rep s θ d k) H x - project (rep s θ (2*d) (parent k)) H x‖ ^ 2

theorem integrable_Ssq (s : Finset ι) (θ : ι → E) (d : ℝ) (H : L²) :
    Integrable (Ssq s θ d H) :=
  SphereProjection.integrable_edges (cells s θ d) (rep s θ d)
    (fun k => rep s θ (2*d) (parent k)) H

/-- Spatial form of the second square function estimate on page 292. -/
theorem square (hn : 2 ≤ n) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hd : 0 < d) (hd' : d ≤ 2) (H : L²) :
    (∫ x, Ssq s θ d H x) ≤ cost n * (1/(2*d))^(2*n-2) * ∫ x, ‖H x‖ ^ 2 :=
  SphereProjection.integral_edges_le (cells s θ d) (rep s θ d)
    (fun k => rep s θ (2*d) (parent k)) H
    (mul_nonneg (cost_nonneg n) (by positivity)) (crossings hn hθ hd hd')

end

end SedenionicHopf.SphereLevel
