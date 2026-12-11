import SedenionicHopf.HopfCapChart

/-!
# Uniform Gaussian multipliers for the thin bands of Theorem 20.19
-/

namespace SedenionicHopf.HopfCapProfile

open EuclideanWirtinger Metric HopfCapChart
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

variable {n : ℕ}

local notation "E" => Source n

private def bump : ContDiffBump (0 : E) := ⟨18,24,by norm_num,by norm_num⟩

/-- A fixed smooth cutoff, dilated only in the radial direction. -/
def multiplier (R r : ℝ) (θ ξ : E) := bump (coords R r θ ξ)

theorem bounds (R r : ℝ) (θ ξ : E) :
    0 ≤ multiplier R r θ ξ ∧ multiplier R r θ ξ ≤ 1 :=
  ⟨bump.nonneg,bump.le_one⟩

theorem smooth (R r : ℝ) (θ : E) : ContDiff ℝ ∞ (multiplier R r θ) := by
  refine bump.contDiff.comp (g := bump) (f := coords R r θ) ?_
  have h : ContDiff ℝ ∞ (fun ξ : E => ⟪ξ,θ⟫) := contDiff_id.inner ℝ contDiff_const
  exact ((contDiff_const.mul (h.sub contDiff_const)).smul contDiff_const).add
    (contDiff_id.sub (h.smul contDiff_const))

variable {R r : ℝ} {θ ξ : Source n}

theorem one (hR : 0 < R) (hθ : ‖θ‖ = 1) (hξ : ξ ∈ cap R r 12 θ) :
    multiplier R r θ ξ = 1 := by
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  change ‖coords R r θ ξ‖ ≤ 18
  let y := coords R r θ ξ
  have h : point R r θ y = ξ := point_coords hR hθ _ _
  have he : ⟪ξ,θ⟫ = r + ⟪y,θ⟫ / R := by
    rw [← h, point]
    simp only [transverse, inner_add_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hθ,one_pow,mul_one,sub_self,add_zero]
  have ht : transverse θ ξ = transverse θ y := by
    rw [transverse,he,← h,point,add_sub_cancel_left]
  have hi := hξ.1
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos hR,div_le_div_iff_of_pos_right hR] at hi
  have hu : ‖transverse θ ξ‖ ≤ 12 := hξ.2
  rw [ht] at hu
  have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [transverse_sq hθ] at hv
  have hw := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hw
  exact le_of_sq_le_sq (by change ‖y‖ ^ 2 ≤ _; linarith only [hv,hw]) (by norm_num)

theorem support (hR : 0 < R) (hθ : ‖θ‖ = 1) (hn : multiplier R r θ ξ ≠ 0) :
    ξ ∈ cap R r 24 θ := by
  apply mem_of_coords hR hθ
  by_contra! h
  exact hn (bump.zero_of_le_dist (by rw [dist_zero_right]; exact h.le))

local notation "P" => (E × ℝ × ℝ × ℝ)

/-- The direction and three scalar parameters range over a fixed compact
set. Taking the last parameter to be zero removes the Gaussian factor. -/
private def profile (w : P × E) : ℂ :=
  let x := ⟪w.2,w.1.1⟫
  (bump w.2 : ℂ) * Real.exp
    (π * (-(2 * w.1.2.1 * x + (w.1.2.2.1 * x)^2 + (‖w.2‖^2 - x^2))) * w.1.2.2.2 / 2)

private theorem smooth_profile : ContDiff ℝ ∞ (profile (n := n)) := by
  have hx : ContDiff ℝ ∞ (fun w : P × E => ⟪w.2,w.1.1⟫) := contDiff_snd.inner ℝ contDiff_fst.fst
  refine (Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp contDiff_snd)).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ?_))
  exact ((contDiff_const.mul ((((contDiff_const.mul contDiff_fst.snd.fst).mul hx).add
    ((contDiff_fst.snd.snd.fst.mul hx).pow 2)).add
      ((contDiff_snd.norm_sq ℝ).sub (hx.pow 2))).neg).mul contDiff_fst.snd.snd.snd).div_const _

private theorem order (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : P, ‖p‖ ≤ 2 → ∀ z : E,
      ‖iteratedFDeriv ℝ k (fun y => profile (p,y)) z‖ ≤ B := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : P) 2).prod
    (isCompact_closedBall (0 : E) 24)).exists_bound_of_continuousOn
      ((smooth_profile (n := n)).continuous_iteratedFDeriv hk).continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun p hp z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : E) 24
  · let e := ContinuousLinearMap.inr ℝ P E
    have he : ‖e‖ ≤ 1 := by
      refine e.opNorm_le_bound zero_le_one (fun z => ?_)
      change ‖((0 : P),z)‖ ≤ _
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
    have hd : ContDiff ℝ ∞ (fun w => profile ((p,0) + w)) :=
      smooth_profile.comp (contDiff_const.add contDiff_id)
    have ha (z : E) : (p,(0 : E)) + e z = (p,z) := by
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
  · have hs : tsupport (fun y => profile (p,y)) ⊆ closedBall 0 24 := by
      refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
      intro y hy
      rw [mem_closedBall,not_le] at hy
      simp only [profile,bump.zero_of_le_dist hy.le,Complex.ofReal_zero,zero_mul]
    have hz' : iteratedFDeriv ℝ k (fun y => profile (p,y)) z = 0 :=
      Classical.byContradiction fun hn => hz (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn))
    rw [hz',norm_zero]
    exact le_max_left _ _

/-- The same derivative bound controls both the cutoff and its Gaussian
reweighting, to any specified finite order. -/
theorem regular (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {R r t : ℝ}, 1 ≤ R → 0 ≤ r → r ≤ 2*R → 0 ≤ t → t ≤ 1 →
      ∀ θ : E, ‖θ‖ = 1 → Regular N R r 24 A θ (fun ξ =>
        (multiplier R r θ ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)*t/2)) := by
  choose B hB hb using order (n := n)
  have hsum : 0 ≤ ∑ k ∈ Finset.range (N+1), B k := Finset.sum_nonneg fun k _ => hB k
  refine ⟨(∑ k ∈ Finset.range (N+1), B k) + 1, by positivity, ?_⟩
  intro R r t hR hr hr' ht ht' θ hθ
  have hRp := zero_lt_one.trans_le hR
  refine ⟨?_,?_,?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (smooth R r θ)).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
        (((contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))).mul
          contDiff_const).div_const _)))
  · intro ξ hn
    exact support (r := r) (ξ := ξ) hRp hθ (fun h => hn (by simp only [h,Complex.ofReal_zero,zero_mul]))
  · intro k hk z
    let p : P := (θ,r/R,R⁻¹,t)
    have hp : ‖p‖ ≤ 2 := by
      simp only [p,Prod.norm_def,max_le_iff,hθ,
        Real.norm_of_nonneg (by positivity : 0 ≤ r/R),
        Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),Real.norm_of_nonneg ht]
      exact ⟨by norm_num,(div_le_iff₀ hRp).mpr hr',
        (inv_le_one_of_one_le₀ hR).trans (by norm_num),ht'.trans (by norm_num)⟩
    have he : (fun ξ => (multiplier R r θ ξ : ℂ) *
        Real.exp (π*(r^2-‖ξ‖^2)*t/2)) ∘ point R r θ = fun y => profile (p,y) := by
      funext y
      simp only [Function.comp_apply,multiplier,coords_point hRp hθ,
        norm_point R r hθ,profile,p]
      congr 3
      field_simp
      ring
    rw [he]
    exact (hb k p hp z).trans ((Finset.single_le_sum (s := Finset.range (N+1))
      (f := B) (fun i _ => hB i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (le_add_of_nonneg_right zero_le_one))

end
end SedenionicHopf.HopfCapProfile
