import SedenionicHopf.OuterCapKernel

/-!
# Regular Gaussian multipliers in a moving packet chart
-/

namespace SedenionicHopf.DampCoverProfile

open MeasureTheory EuclideanWirtinger Metric Packet
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

open private OuterCapKernel.coords OuterCapKernel.coords_point OuterCapKernel.norm_coords
  from SedenionicHopf.OuterCapKernel

private def bump : ContDiffBump (0 : ℂ) := ⟨18,19,by norm_num,by norm_num⟩

/-- One multiplier for all scales and directions. -/
def multiplier (R r : ℝ) (θ ξ : E) := bump (OuterCapKernel.coords R r θ ξ)

theorem bounds (R r : ℝ) (θ ξ : E) :
    0 ≤ multiplier R r θ ξ ∧ multiplier R r θ ξ ≤ 1 :=
  ⟨bump.nonneg,bump.le_one⟩

private theorem smooth (R r : ℝ) (θ : E) : ContDiff ℝ ∞ (multiplier R r θ) := by
  refine bump.contDiff.comp (g := bump) (f := OuterCapKernel.coords R r θ) ?_
  have he : OuterCapKernel.coords R r θ = fun ξ =>
      (R * (⟪ξ,θ⟫ - r) : ℝ) + (⟪ξ,J θ⟫ : ℝ) * Complex.I :=
    funext fun ξ => (Complex.re_add_im (OuterCapKernel.coords R r θ ξ)).symm
  rw [he]
  have h (a : E) : ContDiff ℝ ∞ (fun ξ : E => ⟪ξ,a⟫) := contDiff_id.inner ℝ contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul ((h θ).sub contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp (h (J θ))).mul contDiff_const)

theorem continuous_multiplier (R r : ℝ) (θ : E) : Continuous (multiplier R r θ) :=
  (smooth R r θ).continuous

variable {R r l : ℝ} {θ ξ : E}

theorem one (hR : 0 < R) (hξ : ξ ∈ cap R r 9 θ) : multiplier R r θ ξ = 1 := by
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (OuterCapKernel.norm_coords hR hξ).trans (by change (2:ℝ)*9 ≤ 18; norm_num)

theorem support (hR : 0 < R) (hn : multiplier R r θ ξ ≠ 0) : ξ ∈ cap R r 19 θ := by
  let z := OuterCapKernel.coords R r θ ξ
  have hz : ‖z‖ ≤ 19 := by
    by_contra! h
    exact hn (bump.zero_of_le_dist (by rw [dist_zero_right]; exact h.le))
  refine ⟨?_,(Complex.abs_im_le_norm z).trans hz⟩
  have hx := (Complex.abs_re_le_norm z).trans hz
  simp only [z,OuterCapKernel.coords,abs_mul,abs_of_pos hR] at hx
  exact (le_div_iff₀' hR).mpr hx

local notation "P" => ℝ × ℝ × ℝ

/-- The three parameters are r/R, the reciprocal scale and 1/l. -/
private def profile (w : P × ℂ) : ℂ :=
  (bump w.2 : ℂ) * Real.exp
    (π * (-(2 * w.1.1 * w.2.re + (w.1.2.1 * w.2.re)^2 + w.2.im^2)) * w.1.2.2 / 2)

private theorem smooth_profile : ContDiff ℝ ∞ profile := by
  have hr : ContDiff ℝ ∞ (fun w : P × ℂ => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have hi : ContDiff ℝ ∞ (fun w : P × ℂ => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  refine (Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp contDiff_snd)).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ?_))
  exact ((contDiff_const.mul ((((contDiff_const.mul contDiff_fst.fst).mul hr).add
    ((contDiff_fst.snd.fst.mul hr).pow 2)).add (hi.pow 2)).neg).mul
      contDiff_fst.snd.snd).div_const _

private theorem order (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : P, ‖p‖ ≤ 2 → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ k (fun y => profile (p,y)) z‖ ≤ B := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : P) 2).prod
    (isCompact_closedBall (0 : ℂ) 19)).exists_bound_of_continuousOn
      (smooth_profile.continuous_iteratedFDeriv hk).continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun p hp z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) 19
  · let e := ContinuousLinearMap.inr ℝ P ℂ
    have he : ‖e‖ ≤ 1 := by
      refine e.opNorm_le_bound zero_le_one (fun z => ?_)
      change ‖((0 : P),z)‖ ≤ _
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
    have hd : ContDiff ℝ ∞ (fun w => profile ((p,0) + w)) :=
      smooth_profile.comp (contDiff_const.add contDiff_id)
    have ha (z : ℂ) : (p,(0 : ℂ)) + e z = (p,z) := by
      change (p + 0,0 + z) = _
      rw [add_zero,zero_add]
    have hf : (fun y => profile (p,y)) = (fun w => profile ((p,0) + w)) ∘ e := by
      funext y
      rw [Function.comp_apply,ha]
    rw [hf,e.iteratedFDeriv_comp_right hd z hk,iteratedFDeriv_comp_add_left,ha]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans ?_
    exact (hB (p,z) ⟨by simpa using hp,hz⟩).trans (le_max_right _ _)
  · have hs : tsupport (fun y => profile (p,y)) ⊆ closedBall 0 19 := by
      refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
      intro y hy
      rw [mem_closedBall,not_le] at hy
      simp only [profile,bump.zero_of_le_dist hy.le,Complex.ofReal_zero,zero_mul]
    have hz' : iteratedFDeriv ℝ k (fun y => profile (p,y)) z = 0 :=
      Classical.byContradiction fun hn => hz (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn))
    rw [hz',norm_zero]
    exact le_max_left _ _

private theorem norm_point (R r : ℝ) (hθ : ‖θ‖ = 1) (z : ℂ) :
    ‖point R r θ z‖ ^ 2 = (r + z.re / R) ^ 2 + z.im ^ 2 := by
  have ho : ⟪J θ,θ⟫ = 0 := (real_inner_comm θ _).trans
    ((ComplexStructure.canonical 1).inner_self_J θ)
  have ho' : ⟪θ,J θ⟫ = 0 := (ComplexStructure.canonical 1).inner_self_J θ
  have hj : ‖J θ‖ = 1 := ((ComplexStructure.canonical 1).norm_J θ).trans hθ
  rw [PacketChart.sq θ hθ]
  simp only [point,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hθ,hj,ho,ho',one_pow,mul_one,mul_zero,add_zero,zero_add]

/-- On the packet chart the exponent is a quadratic polynomial with
coefficients in a fixed compact set. This controls all required orders. -/
theorem regular :
    ∃ A : ℝ, 0 < A ∧ ∀ {R r l : ℝ}, 1 ≤ R → 0 ≤ r → r ≤ 2*R → 1 ≤ l →
      ∀ θ : E, ‖θ‖ = 1 → Regular R r 19 A θ (fun ξ =>
        (multiplier R r θ ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)/(2*l))) := by
  choose B hB hb using order
  have hsum : 0 ≤ ∑ k ∈ Finset.range 13, B k := Finset.sum_nonneg fun k _ => hB k
  refine ⟨(∑ k ∈ Finset.range 13, B k) + 1, by positivity, ?_⟩
  intro R r l hR hr hr' hl θ hθ
  have hRp := zero_lt_one.trans_le hR
  have hlp := zero_lt_one.trans_le hl
  refine ⟨?_,?_,?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (smooth R r θ)).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
        ((contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))).div_const _)))
  · intro ξ hn
    exact support hRp (fun h => hn (by simp only [h,Complex.ofReal_zero,zero_mul]))
  · intro k hk z
    let p : P := (r/R,R⁻¹,l⁻¹)
    have hp : ‖p‖ ≤ 2 := by
      simp only [p,Prod.norm_def,max_le_iff,
        Real.norm_of_nonneg (by positivity : 0 ≤ r/R),
        Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
        Real.norm_of_nonneg (by positivity : 0 ≤ l⁻¹)]
      exact ⟨(div_le_iff₀ hRp).mpr hr',
        (inv_le_one_of_one_le₀ hR).trans (by norm_num),
        (inv_le_one_of_one_le₀ hl).trans (by norm_num)⟩
    have he : (fun ξ => (multiplier R r θ ξ : ℂ) *
        Real.exp (π*(r^2-‖ξ‖^2)/(2*l))) ∘ point R r θ = fun y => profile (p,y) := by
      funext y
      simp only [Function.comp_apply,multiplier,OuterCapKernel.coords_point hRp hθ,
        norm_point R r hθ,profile,p]
      congr 3
      field_simp
      ring
    rw [he]
    exact (hb k p hp z).trans ((Finset.single_le_sum (s := Finset.range 13)
      (f := B) (fun i _ => hB i) (Finset.mem_range.mpr (by omega : k < 13))).trans
        (le_add_of_nonneg_right zero_le_one))

end
end SedenionicHopf.DampCoverProfile
