import SedenionicHopf.SphereLevel
import SedenionicHopf.SphereDamping

/-!
# From the single root to individual Hopf directions

At each mesh all packets in a cell use its representative's projection.
The same representative occurs in both adjacent differences. The estimates
are a.e. statements for a fixed real input in L², with no choice of a
pointwise version of the Fourier transform.
-/

namespace SedenionicHopf.SphereTree

open MeasureTheory EuclideanWirtinger Finset SphereLevel OuterProjection

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type} {s : Finset ι} {θ : ι → Source n}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def mesh (j : ℕ) : ℝ := 4 / (2:ℝ)^j

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

theorem twice_mesh (j : ℕ) : 2 * mesh (j+1) = mesh j := by
  unfold mesh
  rw [pow_succ]
  field_simp
  ring

theorem child_size (j : ℕ) : mesh (j+1) ≤ 2 := by
  have h : mesh j ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [← twice_mesh j] at h
  linarith

/-- The first mesh fine enough to separate a 1/R-sample also has inverse
width at most twice the dimension times R. -/
theorem depth (hn : 2 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    ∃ L : ℕ, ((2*n : ℕ) : ℝ) * mesh L < 1/R ∧
      1 / mesh L ≤ 2 * ((2*n : ℕ) : ℝ) * R := by
  classical
  let m : ℝ := ((2*n : ℕ) : ℝ)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ 2*n by omega)
  have hp := zero_lt_one.trans_le hR
  have h := pow_unbounded_of_one_lt (4*m*R) (by norm_num : (1:ℝ) < 2)
  let L := Nat.find h
  have hl : 4*m*R < (2:ℝ)^L := Nat.find_spec h
  have hu : (2:ℝ)^L ≤ 8*m*R := by
    cases he : L with
    | zero =>
      rw [pow_zero]
      have hmr := one_le_mul_of_one_le_of_one_le hm hR
      linarith
    | succ j =>
      have hj : j < Nat.find h := by change j < L; omega
      have hj' : (2:ℝ)^j ≤ 4*m*R := le_of_not_gt (Nat.find_min h hj)
      rw [pow_succ]
      linarith
  refine ⟨L, ?_, ?_⟩
  · change m * (4 / (2:ℝ)^L) < 1/R
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^L) hp]
    linarith
  · change 1 / (4 / (2:ℝ)^L) ≤ 2*m*R
    rw [div_div_eq_mul_div, one_mul, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    linarith

def Fsq (s : Finset ι) (θ : ι → E) (d : ℝ) (a : ι → ℂ) : ℝ :=
  SphereGroups.Fsq s (cells s θ d) (label θ d) a

def value (s : Finset ι) (θ : ι → E) (d : ℝ) (a : ι → ℂ) (H : L²) (x : E) : ℂ :=
  ∑ i ∈ s, a i * Complex.exp (-2 * project (rep s θ d (label θ d i)) H x)

variable {H : Lp ℂ 2 (volume : Measure (Source n))} {b : Source n → ℝ}

private theorem re_rep (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hb : ∀ᵐ x, H x = (b x : ℂ))
    (d : ℝ) : ∀ᵐ x, ∀ k ∈ cells s θ d, (project (rep s θ d k) H x).re = b x / 2 := by
  refine (ae_ball_iff (cells s θ d).countable_toSet).mpr fun k hk => project_real_ae ?_ hb
  exact norm_ne_zero_iff.mp (by rw [rep_unit hθ hk]; norm_num)

/-- A pointwise difference of adjacent damped sums is controlled by exactly
the two square functions in the level estimates. -/
theorem edge (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hb : ∀ᵐ x, H x = (b x : ℂ))
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x, ∀ a : ι → ℂ, ‖value s θ d a H x - value s θ (2*d) a H x‖ ≤
      2 * Real.exp (-b x) * Real.sqrt (Fsq s θ d a) * Real.sqrt (Ssq s θ d H x) := by
  filter_upwards [re_rep hθ hb d, re_rep hθ hb (2*d)] with x hu hv
  intro a
  have h := SphereDamping.damped s (cells s θ d) (label θ d) a
    (fun k => project (rep s θ d k) H x)
    (fun k => project (rep s θ (2*d) (SphereGrid.parent k)) H x)
    (fun _ hi => occupied hi θ d) hu (fun _ hk => hv _ (occupied_parent hd hk))
  simp_rw [parent_label θ hd] at h
  exact h

private theorem root (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hb : ∀ᵐ x, H x = (b x : ℂ)) :
    ∀ᵐ x, ∀ a : ι → ℂ, ‖value s θ (mesh 0) a H x‖ =
      ‖∑ i ∈ s, a i‖ * Real.exp (-b x) := by
  rcases s.eq_empty_or_nonempty with hs | ⟨i,hi⟩
  · simp [hs, value]
  have hl : ∀ i ∈ s, label θ (mesh 0) i = 0 := by
    intro j hj
    simpa only [label, mesh, pow_zero, div_one] using SphereGrid.root (axes n) (hθ j hj)
  have h0 := occupied hi θ (mesh 0)
  rw [hl i hi] at h0
  have hn : rep s θ (mesh 0) 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [rep_unit hθ h0]; norm_num)
  filter_upwards [norm_exp_project_ae hn hb] with x hx
  intro a
  rw [← hx, ← norm_mul, Finset.sum_mul]
  exact congrArg norm (sum_congr rfl fun j hj => by rw [hl j hj])

/-- The full finite telescope. The real-valued input is fixed, while the
coefficients may be chosen after x, in particular as the values aᵢ(x). -/
theorem damped (hθ : ∀ i ∈ s, ‖θ i‖ = 1) (hb : ∀ᵐ x, H x = (b x : ℂ))
    {ρ : ℝ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ ≤ ‖θ i - θ j‖)
    {L : ℕ} (hl : ((2*n : ℕ) : ℝ) * mesh L < ρ) :
    ∀ᵐ x, ∀ a : ι → ℂ, ‖∑ i ∈ s, a i * Complex.exp (-2 * project (θ i) H x)‖ ≤
      ‖∑ i ∈ s, a i‖ * Real.exp (-b x) +
      ∑ j ∈ range L, 2 * Real.exp (-b x) * Real.sqrt (Fsq s θ (mesh (j+1)) a) *
        Real.sqrt (Ssq s θ (mesh (j+1)) H x) := by
  have h := (ae_ball_iff (range L).countable_toSet).mpr
    (fun j _ => edge hθ hb (mesh_pos (j+1)))
  filter_upwards [h, root hθ hb] with x he hr
  intro a
  let f (j : ℕ) := value s θ (mesh j) a H x
  have hf : f L = ∑ i ∈ s, a i * Complex.exp (-2 * project (θ i) H x) := by
    unfold f value
    exact sum_congr rfl fun i hi => by rw [leaf (mesh_pos L) hl hsep hi]
  have htel : f L = f 0 + ∑ j ∈ range L, (f (j+1) - f j) := by
    rw [sum_range_sub, add_comm, sub_add_cancel]
  rw [← hf, htel, ← hr a]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine sum_le_sum fun j hj => ?_
  have hj' := he j hj a
  rw [twice_mesh] at hj'
  exact hj'

end

end SedenionicHopf.SphereTree
