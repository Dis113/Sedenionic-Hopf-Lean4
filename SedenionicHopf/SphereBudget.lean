import SedenionicHopf.SphereScale
import SedenionicHopf.SphereClip
import SedenionicHopf.SphereLog

/-!
# Averaging the root and edge costs in Theorem 20.19

Use Cauchy–Schwarz first in x and then in the center y. The center
majorant only involves scalar row integrals. Its definition does not
depend on the representatives of the directional projections.
-/

namespace SedenionicHopf.SphereBudget

open MeasureTheory EuclideanWirtinger Finset SphereTree SphereWindow SphereClip
  SphereScale Chapter20HopfDirections OuterProjectionFourier
open OuterBudget (Bound)

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

theorem sum_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, Bound μ (g i) (c i)) :
    Bound μ (fun x => ∑ i ∈ s, g i x) (∑ i ∈ s, c i) := by
  have hi := fun i hi => (h i hi).1
  exact ⟨integrable_finset_sum s hi, fun x => sum_nonneg fun i hi => (h i hi).2.1 x,
    (integral_finset_sum s hi).trans_le (sum_le_sum fun i hi => (h i hi).2.2)⟩

theorem rows {R C : ℝ} {W : E × E → ℝ} (hw : Bound (plane n R) W C) :
    ∀ᵐ y ∂gamma n R, Bound volume (fun x => W (y,x)) (row W y) := by
  filter_upwards [hw.1.prod_right_ae] with y hy
  exact ⟨hy, fun _ => hw.2.1 _, le_rfl⟩

/-- The first packet estimate controls both the root and every child partition. -/
theorem packets {s : Finset ι} {θ : ι → E} {N : ℕ} {R l j B P U : ℝ}
    {m : ι → E → ℝ} {a : ι → L²} {f : L²}
    (hP : 0 ≤ P) (hc : Covered N R l j B P s θ m)
    (ha : ∀ i ∈ s, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ)
    (he : (∑ i ∈ s, ∫ x, ‖a i x‖ ^ 2) ≤ U) :
    Bound volume (fun x => ‖∑ i ∈ s, a i x‖^2) (P * U) ∧
    ∀ k, Bound volume (energy s θ a k) (P * U) := by
  have ht : MemLp (fun x => ∑ i ∈ s, a i x) 2 :=
    memLp_finset_sum _ (f := fun i x => a i x) fun _ _ => Lp.memLp _
  refine ⟨⟨ht.norm.integrable_sq, fun _ => sq_nonneg _,
    (SphereGroups.block hc ha (Subset.refl s)).trans (mul_le_mul_of_nonneg_left he hP)⟩, ?_⟩
  intro k
  let d := mesh (k+1)
  exact ⟨SphereGroups.integrable_Fsq s (SphereLevel.cells s θ d) (SphereLevel.label θ d) a,
    fun _ => SphereGroups.Fsq_nonneg _ _ _ _,
    by simpa only [mul_one] using SphereGroups.grouped (D := U) (V := 1) hP hc ha
        (by simpa only [mul_one] using he) (SphereLevel.cells s θ d) (SphereLevel.label θ d)⟩

def logs (D : ℕ) (R A : ℝ) (f : E → ℂ) (t : E × E) := SphereLog.H D R A f t ^ 2

def cost (D L : ℕ) (R A C : ℝ) (f : E → ℂ) (s : Finset ι) (θ : ι → E)
    (a : ι → L²) (y : E) : ℝ :=
  C * A * (row (localize R (root A f s a)) y +
    ∑ j ∈ range L, 2 * (Real.sqrt (row (localize R (energy s θ a j)) y) *
      Real.sqrt (weight n j * row (logs D R A f) y)))

variable {D L : ℕ} {R A C X U : ℝ} {s : Finset ι} {θ : ι → Source n}
  {a : ι → Lp ℂ 2 (volume : Measure (Source n))} {f : Source n → ℂ}

/-- Integrate the center majorant one level at a time. -/
theorem outer (hC : 0 ≤ C) (hA : 0 < A)
    (hr : Bound (plane n R) (localize R (root A f s a)) (mass n * (Real.sqrt X * Real.sqrt U)))
    (he : ∀ j, Bound (plane n R) (localize R (energy s θ a j)) (mass n * U))
    (hh : Bound (plane n R) (logs D R A f) (2 * (mass n * X))) (L : ℕ) :
    Bound (gamma n R) (cost D L R A C f s θ a) (estimate n L C A X U) := by
  unfold cost estimate
  refine OuterBudget.scale (mul_nonneg hC hA.le) (OuterBudget.add (average hr) ?_)
  apply sum_bound
  exact fun j _ => OuterBudget.scale (by norm_num : (0 : ℝ) ≤ 2)
    (OuterBudget.pair (average (he j)) (OuterBudget.scale (weight_nonneg n j) (average hh)))

theorem jumps (hn : 2 ≤ n) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    {F : L²} {y : E} (hF : ∀ᵐ x, F x = (SphereLog.H D R A f (y,x) : ℂ)) (j : ℕ) :
    Bound volume (SphereLevel.Ssq s θ (mesh (j+1)) F)
      (weight n j * row (logs D R A f) y) := by
  have h := SphereLevel.square hn hθ (mesh_pos (j+1)) (child_size j) F
  have hi : (∫ x, ‖F x‖^2) = row (logs D R A f) y := by
    unfold row logs
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [twice_mesh, hi] at h
  exact ⟨SphereLevel.integrable_Ssq _ _ _ _, fun _ => sum_nonneg fun _ _ => sq_nonneg _, h⟩

/-- Integrate at a fixed center. The same exceptional set works for
every choice of the L² representative of the logarithmic height. -/
theorem clipped (hn : 2 ≤ n) (hD : 4*n ≤ D) (hR : 0 < R) (hA : 0 < A)
    (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    (hl : ((2*n : ℕ) : ℝ) * mesh L < 1/R)
    (hf : Measurable f) (hi : Bound volume (fun x => ‖f x‖ / A) X)
    (ht : Bound volume (fun x => ‖∑ i ∈ s, a i x‖^2) U)
    (hu : ∀ j, Bound volume (energy s θ a j) U)
    {χ : E → ℝ} (hC : 0 ≤ C) (hm : Measurable χ)
    (hχ : ∀ z, (1+‖z‖)^(D+4*n) * χ z ^ 2 ≤ C) :
    Bound (gamma n R) (cost D L R A C f s θ a) (estimate n L C A X U) ∧
    ∀ᵐ y ∂gamma n R, ∀ F : L², (∀ᵐ x, F x = (SphereLog.H D R A f (y,x) : ℂ)) →
      Bound volume (fun x => χ (scaled R y x)^2 * ‖f x‖ * ‖damp s θ a F x‖)
        (cost D L R A C f s θ a y) := by
  have hr := local_bound hn hR (OuterBudget.pair hi ht)
  have he := fun j => local_bound hn hR (hu j)
  have hh := SphereLog.square hn hD hR hA hf hi
  refine ⟨outer hC hA hr he hh L, ?_⟩
  have he' := (ae_ball_iff (range L).countable_toSet).mpr (fun j _ => rows (he j))
  filter_upwards [rows hr, he'] with y hy hz
  intro F hF
  have h := OuterBudget.scale (mul_nonneg hC hA.le) (OuterBudget.add hy
    (sum_bound (range L) (fun j hj => OuterBudget.scale (by norm_num : (0 : ℝ) ≤ 2)
      (OuterBudget.pair (hz j hj) (jumps hn hθ hF j)))))
  have hχm := hm.comp (show Continuous (scaled R y) by unfold scaled; fun_prop).measurable
  have hle := (SphereTree.damped hθ hF hsep hl).mono fun x hx =>
    pointwise (s := s) (θ := θ) (a := a) (F := F) (f := f) (L := L) (D := D)
      hR hA hχ y x (hx (fun i => a i x))
  have hj := h.1.mono' (((hχm.pow_const (2:ℕ)).mul hf.norm).mul
    (measurable_damp s θ a F).norm).aestronglyMeasurable
      (hle.mono fun x hx => by rw [Real.norm_of_nonneg (by positivity)]; exact hx)
  exact ⟨hj, fun x => by positivity, (integral_mono_ae hj h.1 hle).trans h.2.2⟩

end
end SedenionicHopf.SphereBudget
