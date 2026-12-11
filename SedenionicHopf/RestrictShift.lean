import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Removing exterior coefficients by a regular representation

A square-summable error sequence is itself a matrix coefficient. Pair a
scaled point mass with a rescaled copy of the sequence, balancing the
two norms. Orthogonal addition then cancels the error at every sample.
-/

namespace SedenionicHopf.RestrictShift

set_option maxHeartbeats 600000

open scoped InnerProductSpace ENNReal
noncomputable section

variable {Γ : Type*} [AddCommGroup Γ]

private def move (a : Γ) (v : ℓ²(Γ, ℂ)) : ℓ²(Γ, ℂ) :=
  ⟨fun i => v (i - a), by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (fun i => v (i - a)) 2
    exact (memℓp_gen_iff hp).2 ((Equiv.subRight a).summable_iff.mpr ((lp.memℓp v).summable hp))⟩

private def shift (a : Γ) : ℓ²(Γ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Γ, ℂ) where
  toFun := move a
  invFun := move (-a)
  left_inv v := by
    apply lp.ext
    funext i
    change v (i - -a - a) = v i
    simp
  right_inv v := by
    apply lp.ext
    funext i
    change v (i - a - -a) = v i
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    exact (Equiv.subRight a).tsum_eq (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal)

private theorem shift_add (a b : Γ) (v : ℓ²(Γ, ℂ)) :
    shift a (shift b v) = shift (a + b) v := by
  apply lp.ext
  funext i
  change v (i - a - b) = v (i - (a+b))
  rw [sub_sub]

private theorem shift_point [DecidableEq Γ] (a : Γ) (t : ℂ) :
    shift a (lp.single (E := fun _ : Γ => ℂ) 2 0 t) = lp.single (E := fun _ : Γ => ℂ) 2 a t := by
  apply lp.ext
  funext i
  change lp.single (E := fun _ : Γ => ℂ) 2 0 t (i-a) =
    lp.single (E := fun _ : Γ => ℂ) 2 a t i
  by_cases h : i = a
  · subst i
    simp
  · rw [lp.single_apply_ne _ _ _ (sub_ne_zero.mpr h), lp.single_apply_ne _ _ _ h]

private theorem balance (v : ℓ²(Γ, ℂ)) :
    ∃ g h : ℓ²(Γ, ℂ), ‖g‖ ^ 2 = ‖v‖ ∧ ‖h‖ ^ 2 = ‖v‖ ∧
      ∀ a, ⟪shift a h, g⟫_ℂ = v a := by
  classical
  by_cases hv : v = 0
  · subst v
    exact ⟨0,0,by simp,by simp,by simp⟩
  let t := Real.sqrt ‖v‖
  have ht : 0 < t := Real.sqrt_pos.2 (norm_pos_iff.mpr hv)
  have he : t^2 = ‖v‖ := Real.sq_sqrt (norm_nonneg _)
  refine ⟨(t : ℂ)⁻¹ • v, lp.single (E := fun _ : Γ => ℂ) 2 0 t, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← he]
    field_simp
    ring
  · rw [lp.norm_single (by norm_num), Complex.norm_real, Real.norm_eq_abs, sq_abs, he]
  · intro a
    rw [shift_point, lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    change (_ : ℂ) * v a * (starRingEnd ℂ) (t : ℂ) = _
    rw [Complex.conj_ofReal]
    have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def pair (x : H) (y : ℓ²(Γ, ℂ)) : WithLp 2 (H × ℓ²(Γ, ℂ)) :=
  (WithLp.equiv 2 _).symm (x,y)

private def together (u : H ≃ₗᵢ[ℂ] H) (a : Γ) :
    WithLp 2 (H × ℓ²(Γ, ℂ)) ≃ₗᵢ[ℂ] WithLp 2 (H × ℓ²(Γ, ℂ)) where
  toFun x := pair (u x.fst) (shift a x.snd)
  invFun x := pair (u.symm x.fst) ((shift a).symm x.snd)
  left_inv x := by simp [pair]; rfl
  right_inv x := by simp [pair]; rfl
  map_add' x y := by simp [pair]; rfl
  map_smul' c x := by simp [pair]; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [WithLp.prod_norm_sq_eq_of_L2, pair]

/-- Add a square-summable sequence to a matrix coefficient. -/
theorem augment (U : Γ → H ≃ₗᵢ[ℂ] H) (g h : H) (hU : ∀ a b v, U a (U b v) = U (a+b) v)
    (e : Γ → ℂ) (he : Summable fun i => ‖e i‖ ^ 2) :
    ∃ (G K : WithLp 2 (H × ℓ²(Γ, ℂ)))
      (V : Γ → WithLp 2 (H × ℓ²(Γ, ℂ)) ≃ₗᵢ[ℂ] WithLp 2 (H × ℓ²(Γ, ℂ))) (t : ℝ),
      t^2 = ∑' i, ‖e i‖^2 ∧ ‖G‖^2 = ‖g‖^2 + t ∧ ‖K‖^2 = ‖h‖^2 + t ∧
      (∀ a b v, V a (V b v) = V (a+b) v) ∧
      ∀ a, ⟪V a K, G⟫_ℂ = ⟪U a h, g⟫_ℂ + e a := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let v : ℓ²(Γ, ℂ) := ⟨e, (memℓp_gen_iff hp).mpr (by norm_cast)⟩
  obtain ⟨g',h',hg,hh,hc⟩ := balance v
  refine ⟨pair g g', pair h h', fun a => together (U a) a, ‖v‖, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := lp.norm_rpow_eq_tsum hp v
    exact_mod_cast h₁
  · simp [WithLp.prod_norm_sq_eq_of_L2, pair, hg]
  · simp [WithLp.prod_norm_sq_eq_of_L2, pair, hh]
  · intro a b x
    change pair (U a (U b x.fst)) (shift a (shift b x.snd)) =
      pair (U (a+b) x.fst) (shift (a+b) x.snd)
    rw [hU, shift_add]
  · intro a
    change ⟪U a h, g⟫_ℂ + ⟪shift a h', g'⟫_ℂ = _
    rw [hc]

end
end SedenionicHopf.RestrictShift
