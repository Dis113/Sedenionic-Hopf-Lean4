import SedenionicHopf.HopfNetBase
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sampling the Hopf circles in Theorem 20.19

Projecting a chordal net on the unit circle onto the real axis covers
the full interval from −1 to 1. This gives the lower bound on the number
of phases and saves one power of R in the count of circles.
-/

namespace SedenionicHopf.HopfNet

open MeasureTheory EuclideanWirtinger HopfNetBase

variable {R : ℝ}

private theorem project {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = x := by
  refine ⟨⟨x, Real.sqrt (1-x^2)⟩,?_,rfl⟩
  have hh : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x * x + Real.sqrt (1-x^2) * Real.sqrt (1-x^2) = 1^2
  rw [Real.mul_self_sqrt hh]
  ring

/-- The real projections of the closed chord balls cover an interval
of length two, and each projection has length at most twice the radius. -/
theorem phase_count (hR : 0 < R) {t : Finset ℂ}
    (hc : ∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ t, ‖z - w‖ ≤ 1/R) :
    R ≤ (t.card : ℝ) := by
  let I (z : ℂ) := Set.Icc (z.re - 1/R) (z.re + 1/R)
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ z ∈ t, I z := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := project hx
    obtain ⟨w,hw,hd⟩ := hc z hz
    have ha := abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans hd)
    rw [Complex.sub_re] at ha
    exact Set.mem_iUnion₂.mpr ⟨w,hw,by constructor <;> linarith only [ha]⟩
  have hfin : IsCompact (⋃ z ∈ t, I z) := t.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have hv (z : ℂ) : volume.real (I z) = 2/R := by
    have hp : 0 < 1/R := by positivity
    have hlo : z.re - 1/R ≤ z.re + 1/R := by linarith only [hp]
    unfold I
    rw [Real.volume_real_Icc_of_le hlo]
    ring
  have h := (measureReal_mono (μ := volume) hsub hfin.measure_lt_top.ne).trans
    (measureReal_biUnion_finset_le t I)
  rw [Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h
  simp only [hv,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hR] at h
  linarith only [h]

/-- One family of phases works on all the circles. -/
theorem phases (hR : 0 < R) :
    ∃ t : Finset ℂ, (∀ z ∈ t, ‖z‖ = 1) ∧ R ≤ (t.card : ℝ) ∧
      (∀ z ∈ t, ∀ w ∈ t, z ≠ w → 1/R ≤ ‖z-w‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ t, ‖z-w‖ ≤ 1/R := by
  obtain ⟨t,ht,hs,hc⟩ := HopfNetBase.maximal hR (fun z w : ℂ => 1/R ≤ ‖z-w‖)
    (fun z w h => by change 1/R ≤ ‖w-z‖; rw [norm_sub_rev]; exact h) (fun _ _ h => h)
  have hcover : ∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ t, ‖z-w‖ ≤ 1/R := by
    intro z hz
    obtain ⟨w,hw,h⟩ := hc z hz
    exact ⟨w,hw,(lt_of_not_ge h).le⟩
  exact ⟨t,ht,phase_count hR hcover,hs,hcover⟩

/-- At separation 1/R the Cartesian product of the orbit representatives
and the phase net covers the full sphere at chordal radius 2/R. -/
theorem directions (n : ℕ) (hR : 0 < R) :
    ∃ (s : Finset (Source n)) (t : Finset ℂ),
      (∀ x ∈ s, ‖x‖ = 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ z : ℂ, ‖z‖ = 1 → 1/R ≤ ‖x - z • y‖) ∧
      (∀ z ∈ t, ‖z‖ = 1) ∧ R ≤ (t.card : ℝ) ∧
      (∀ z ∈ t, ∀ w ∈ t, z ≠ w → 1/R ≤ ‖z-w‖) ∧
      (∀ i ∈ s ×ˢ t, ‖i.2 • i.1‖ = 1) ∧
      (∀ i ∈ s ×ˢ t, ∀ j ∈ s ×ˢ t, i ≠ j → 1/R ≤ ‖i.2 • i.1 - j.2 • j.1‖) ∧
      ∀ u : Source n, ‖u‖ = 1 → ∃ i ∈ s ×ˢ t, ‖u - i.2 • i.1‖ ≤ 2/R := by
  obtain ⟨s,hu,hs,hc⟩ := circles n hR
  obtain ⟨t,hv,ht,hsep,hcov⟩ := phases hR
  refine ⟨s,t,hu,hs,hv,ht,hsep,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hx,hz⟩ := Finset.mem_product.mp hi
    rw [norm_smul,hv _ hz,hu _ hx,one_mul]
  · intro i hi j hj hij
    obtain ⟨hx,hz⟩ := Finset.mem_product.mp hi
    obtain ⟨hy,hw⟩ := Finset.mem_product.mp hj
    by_cases h : i.1 = j.1
    · rw [h,← sub_smul,norm_smul,hu _ hy,mul_one]
      exact hsep _ hz _ hw (fun he => hij (Prod.ext h he))
    rw [rotate _ _ (hv _ hz),smul_smul]
    exact hs _ hx _ hy h _ (by rw [norm_mul,norm_inv,hv _ hz,hv _ hw,inv_one,one_mul])
  · intro u h
    obtain ⟨x,hx,z,hz,hd⟩ := hc u h
    obtain ⟨w,hw,he⟩ := hcov z hz
    refine ⟨(x,w),Finset.mem_product.mpr ⟨hx,hw⟩,?_⟩
    have hdist := dist_triangle u (z • x) (w • x)
    simp only [dist_eq_norm,← sub_smul,norm_smul,hu _ hx,mul_one] at hdist
    change ‖u - w • x‖ ≤ 2/R
    exact hdist.trans ((add_le_add hd he).trans_eq (by ring))

end SedenionicHopf.HopfNet
