import SedenionicHopf.PacketKernel
import SedenionicHopf.PacketTube
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A reproducing multiplier for thin caps in Lemma 20.18

Rescale a single smooth bump in the cap coordinates. Its inverse transform
is bounded by the same positive tube that occurs in the square estimate.
-/

namespace SedenionicHopf.OuterCapKernel

open MeasureTheory Metric EuclideanWirtinger Packet
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private PacketKernel.inverse PacketKernel.dual from SedenionicHopf.PacketKernel

variable {M R : ℝ} {θ : Source 1}

private def coords (R r : ℝ) (θ ξ : Source 1) : ℂ :=
  ⟨R * (⟪ξ,θ⟫ - r), ⟪ξ,J θ⟫⟩

private theorem continuous_coords (R r : ℝ) (θ : Source 1) : Continuous (coords R r θ) := by
  have he : coords R r θ = fun ξ =>
      (R * (⟪ξ,θ⟫ - r) : ℝ) + (⟪ξ,J θ⟫ : ℝ) * Complex.I :=
    funext fun ξ => (Complex.re_add_im (coords R r θ ξ)).symm
  rw [he]
  fun_prop

private theorem coords_point (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (z : ℂ) :
    coords R r θ (point R r θ z) = z := by
  have ho : ⟪J θ,θ⟫ = 0 := (real_inner_comm θ _).trans
    ((ComplexStructure.canonical 1).inner_self_J θ)
  have ho' : ⟪θ,J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
  have hj : ‖J θ‖ = 1 := ((ComplexStructure.canonical 1).norm_J θ).trans hθ
  apply Complex.ext <;> simp only [coords, point, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ho, ho', hθ, hj, one_pow, mul_one, mul_zero, add_zero,
    zero_add, add_sub_cancel_left, mul_div_cancel₀ _ hR.ne']

private theorem point_coords (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (ξ : Source 1) :
    point R r θ (coords R r θ ξ) = ξ := by
  simp only [coords, point, mul_div_cancel_left₀ _ hR.ne', add_sub_cancel,
    PacketChart.expand θ hθ]

private theorem norm_coords (hR : 0 < R) {r : ℝ} {ξ : Source 1} (h : ξ ∈ cap R r M θ) :
    ‖coords R r θ ξ‖ ≤ 2*M := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ h.2
  simp only [coords, abs_mul, abs_of_pos hR]
  rw [mul_comm]
  exact (le_div_iff₀ hR).mp h.1

private theorem decay {b : ℂ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ closedBall 0 M) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, (1 + |z.re| + |z.im|)^12 * ‖𝓕⁻ b z‖ ≤ K := by
  have bound (k : ℕ) := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (hb.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  obtain ⟨A,ha⟩ := bound 0
  obtain ⟨B,hb'⟩ := bound 12
  let K := 3^12 * (max A B * volume.real (closedBall (0 : ℂ) M))
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), fun z => ?_⟩
  refine (PacketKernelDecay.bound (D := max A B) hb hs ?_ z).trans (le_max_left _ _)
  intro k hk w hw
  have hw' : w ∈ closedBall (0 : ℂ) M := by simpa using hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact (ha w hw').trans (le_max_left _ _)
  · exact (hb' w hw').trans (le_max_right _ _)

/-- The constant is independent of the center, scale and direction of the cap. -/
theorem exists_multiplier (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∃ m : Source 1 → ℂ, Continuous m ∧ HasCompactSupport m ∧
      (∀ ξ ∈ cap R r M θ, m ξ = 1) ∧ ∀ x, ‖𝓕⁻ m x‖ ≤ K * tube R θ x := by
  let b : ContDiffBump (0 : ℂ) := ⟨2*M+1, 2*M+2, by positivity, by linarith⟩
  let ψ : ℂ → ℂ := fun z => b z
  have hp : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hz (z : ℂ) (hn : z ∉ closedBall (0 : ℂ) b.rOut) : ψ z = 0 := by
    simp only [mem_closedBall, not_le] at hn
    simp only [ψ, b.zero_of_le_dist hn.le, Complex.ofReal_zero]
  have hs : tsupport ψ ⊆ closedBall 0 b.rOut :=
    closure_minimal (Function.support_subset_iff'.mpr hz) isClosed_closedBall
  obtain ⟨K,hK,hk⟩ := decay hp hs
  refine ⟨K,hK,?_⟩
  intro R hR r θ hθ
  have hr := zero_lt_one.trans_le hR
  refine ⟨ψ ∘ coords R r θ, hp.continuous.comp (continuous_coords _ _ _), ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) b.rOut).image
      (PacketKernel.smooth_point R r θ).continuous)
    intro ξ hξ
    exact hz _ (fun h => hξ ⟨_,h,point_coords hr hθ r ξ⟩)
  · intro ξ hξ
    have hu : coords R r θ ξ ∈ closedBall (0 : ℂ) b.rIn := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_coords hr hξ).trans (le_add_of_nonneg_right zero_le_one)
    simp only [Function.comp_apply, ψ, b.one_of_mem_closedBall hu, Complex.ofReal_one]
  · intro x
    have he : (ψ ∘ coords R r θ) ∘ point R r θ = ψ :=
      funext fun z => congrArg ψ (coords_point hr hθ r z)
    have hw : 1 + |(PacketKernel.dual R θ x).re| + |(PacketKernel.dual R θ x).im| = weight R 1 θ x := by
      simp only [PacketKernel.dual, weight, abs_div, abs_of_pos hr, div_one]
    have hv := hk (PacketKernel.dual R θ x)
    rw [hw, mul_comm] at hv
    have hw' : 0 < weight R 1 θ x ^ 12 := by rw [← hw]; positivity
    rw [PacketKernel.inverse hr hθ r, he, tube, mul_left_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ hw']
    exact hv

end
end SedenionicHopf.OuterCapKernel
