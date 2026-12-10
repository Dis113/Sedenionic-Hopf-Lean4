import SedenionicHopf.GlobalProjectiveLiftTransport
import SedenionicHopf.GlobalProjectiveLiftSpace
import SedenionicHopf.Chapter20MeanGeometry

/-!
# Local initial lifts for Lemma 20.8

The intrinsic orthogonal projectors are uniformly continuous on any
closed polydisk contained in the holomorphic region. A sufficiently
fine common radial subdivision therefore gives a nonvanishing smooth
frame there. Solving its Dolbeault equation gives an analytic frame
on every strictly smaller polydisk. This construction needs neither
contractivity nor any global regularity of the projective map.
-/

namespace SedenionicHopf.LocalProjectiveLift

open Set Metric
open scoped ContDiff
open CauchyPolydisk EuclideanWirtinger ProjectiveHolomorphic ProjectedCovector
  GlobalProjectiveLiftTransport GlobalProjectiveLiftSpace GlobalProjectiveFrame
  SmoothProjectiveFrame UniformProjectiveChart

noncomputable section

/-- A smooth family of projectors on a compact ball has a smooth fixed
frame as soon as its range at the origin contains a nonzero vector. -/
theorem smooth_frame {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : V → E →L[ℝ] E} {R : ℝ} (hR : 0 < R)
    (hP : ContDiffOn ℝ ∞ P (closedBall 0 R))
    (hid : ∀ x v, P x (P x v) = P x v)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (hbase : P 0 v₀ = v₀) :
    ∃ S : V → E, ContDiffOn ℝ ∞ S (closedBall 0 R) ∧
      (∀ x, P x (S x) = S x) ∧ (∀ x ∈ closedBall 0 R, S x ≠ 0) := by
  have hu := (isCompact_closedBall (0 : V) R).uniformContinuousOn_of_continuous
    hP.continuousOn
  obtain ⟨δ, hδ, hstep⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have hpos : 0 < (N : ℝ) := (div_pos hR hδ).trans hN
  have hsmall : R / N < δ := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hδ).mp hN
  let t : ℕ → ℝ := fun k => (↑(min k N) : ℝ) / N
  let A : ℕ → V → E →L[ℝ] E := fun k x => P (t k • x)
  have hmem (k : ℕ) : MapsTo (fun x => t k • x) (closedBall (0 : V) R)
      (closedBall 0 R) := by
    intro x hx
    have ht : 0 ≤ t k := by unfold t; positivity
    have ht' : t k ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast min_le_right k N)
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hx
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (closedBall 0 R) :=
    hP.comp (contDiffOn_const.smul contDiffOn_id) (hmem k)
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (finiteFrame A v₀ k) (closedBall 0 R) := by
    induction k with
    | zero => exact contDiffOn_const
    | succ k ih => exact (hA (k + 1)).clm_apply ih
  have hA0 (x : V) : A 0 x v₀ = v₀ := by simpa [A, t] using hbase
  have hAid (x : V) (k : ℕ) (v : E) : A k x (A k x v) = A k x v := hid _ v
  refine ⟨finiteFrame A v₀ N, hs N, ?_, ?_⟩
  · intro x
    have hAN : A N x = P x := by simp [A, t, hpos.ne']
    rw [← hAN]
    exact finiteFrame_fixed (hA0 x) (hAid x) N
  · intro x hx
    apply finiteFrame_ne_zero hv₀ (hA0 x) (hAid x)
    intro k
    rw [← dist_eq_norm]
    apply hstep _ (hmem (k + 1) hx) _ (hmem k hx)
    rcases lt_or_ge k N with hk | hk
    · have hdiff : t (k + 1) - t k = 1 / (N : ℝ) := by
        simp only [t, min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le, Nat.cast_succ]
        ring
      rw [dist_eq_norm, ← sub_smul, norm_smul, hdiff, Real.norm_of_nonneg (by positivity),
        one_div, inv_mul_eq_div]
      rw [mem_closedBall, dist_zero_right] at hx
      exact (div_le_div_of_nonneg_right hx hpos.le).trans_lt hsmall
    · have heq : t (k + 1) = t k := by
        simp only [t, min_eq_right hk, min_eq_right (show N ≤ k + 1 by omega)]
      simpa only [heq, dist_self] using hδ

/-- Local holomorphic representatives at each point of a closed polydisk
suffice to construct a single analytic lift on a smaller polydisk. -/
theorem on_polydisk {n d : ℕ} {R r : ℝ} (hR : 0 < R) (hr : r < R)
    {f : Space n → Projectivization ℂ (Source d)}
    (hf : ∀ z ∈ closedPolydisk n R, HasHolomorphicLiftAt f z) :
    ∃ G : Space n → Source d, AnalyticOnNhd ℂ G (polydisk n r) ∧
      ∃ hG : ∀ z ∈ polydisk n r, G z ≠ 0,
        ∀ z (hz : z ∈ polydisk n r), Projectivization.mk ℂ (G z) (hG z hz) = f z := by
  have heq : closedBall (0 : Space n) R = closedPolydisk n R := by
    ext z
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    rfl
  let P : Space n → Source d →L[ℝ] Source d :=
    fun z => (lineProjection (f z)).restrictScalars ℝ
  have hP : ContDiffOn ℝ ∞ P (closedBall 0 R) := by
    rw [heq]
    apply contDiffOn_clm_apply.mpr
    intro e x hx
    exact (contDiffAt_lineProjection_apply
      (hasSmoothLiftAt_of_hasHolomorphicLiftAt (hf x hx)) e).contDiffWithinAt
  have hid : ∀ z v, P z (P z v) = P z v :=
    fun z v => (lineProjection_apply_eq_self_iff (f z) _).mpr (lineProjection_apply_mem (f z) v)
  let v₀ := (f 0).rep
  have hbase : P 0 v₀ = v₀ := by
    apply (lineProjection_apply_eq_self_iff (f 0) v₀).mpr
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (by simp [v₀])
  obtain ⟨S, hS, hfix, hne⟩ := smooth_frame hR hP hid (f 0).rep_nonzero hbase
  rw [heq] at hS hne
  have hsub := polydisk_subset_closedPolydisk n R
  have h0 : ∀ z ∈ polydisk n R, S z ≠ 0 := fun z hz => hne z (hsub hz)
  have hrep : ∀ z (hz : z ∈ polydisk n R), Projectivization.mk ℂ (S z) (h0 z hz) = f z := by
    intro z hz
    have hS' : lineProjection (f z) (S z) = S z := hfix z
    have hp := projectivization_lineProjection (f z) (S z)
      (show lineProjection (f z) (S z) ≠ 0 by rw [hS']; exact h0 z hz)
    simpa only [hS'] using hp
  exact exists_analytic_lift_on_smaller_polydisk hr (hS.mono hsub) h0 hrep
    (fun z hz => hf z (hsub hz))

/-- The initial analytic lift needed in the local reduction of Lemma 20.8.
A closed coordinate polydisk of radius `4T` fits in the prescribed ball.
The lift is analytic on the open polydisk of radius `3T`, which contains
the closed polydisk of radius `2T` used in the gauge estimate. -/
theorem exists_lift {n d : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    {f : Source n → Projectivization ℂ (Source d)}
    (hf : ∀ x ∈ ball (0 : Source n) (20 * Real.sqrt (n : ℝ) * T), HasHolomorphicLiftAt f x) :
    ∃ U : Set (Source n), IsOpen U ∧ euclideanClosedPolydisk n (2 * T) ⊆ U ∧
      ∃ F : Source n → Source d, AnalyticOnNhd ℂ F U ∧
        ∃ h0 : ∀ x ∈ U, F x ≠ 0,
          ∀ x (hx : x ∈ U), Projectivization.mk ℂ (F x) (h0 x hx) = f x := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let g : Space n → Projectivization ℂ (Source d) := fun z => f (e.symm z)
  have hR : 0 < 4 * T := by positivity
  have hg : ∀ z ∈ closedPolydisk n (4 * T), HasHolomorphicLiftAt g z := by
    intro z hz
    apply hasHolomorphicLiftAt_comp_equiv e.symm
    apply hf
    rw [mem_ball_zero_iff]
    apply (Chapter20MeanGeometry.norm_le_sqrt_mul_of_mem_closedPolydisk hR.le
      ((equiv_symm_mem_closedPolydisk_iff z).mpr hz)).trans_lt
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    nlinarith [mul_pos (Real.sqrt_pos.mpr hn) hT]
  obtain ⟨G, hG, hG0, hGrep⟩ := on_polydisk hR (show 3 * T < 4 * T by linarith) hg
  let U := e ⁻¹' polydisk n (3 * T)
  have hU : IsOpen U :=
    (CauchyPolydiskAnalytic.isOpen_polydisk n (3 * T)).preimage e.continuous
  let F : Source n → Source d := fun x => G (e x)
  have hFD : DifferentiableOn ℂ F U :=
    hG.differentiableOn.comp e.differentiable.differentiableOn (fun _ hx => hx)
  have hF0 : ∀ x ∈ U, F x ≠ 0 := fun x hx => hG0 (e x) hx
  refine ⟨U, hU, ?_, F,
    FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hU hFD, hF0, ?_⟩
  · intro x hx j
    exact (hx j).trans_lt (by linarith : 2 * T < 3 * T)
  · intro x hx
    simpa only [g, ContinuousLinearEquiv.symm_apply_apply] using hGrep (e x) hx

end
end SedenionicHopf.LocalProjectiveLift
