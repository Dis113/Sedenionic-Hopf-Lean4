import SedenionicHopf.ComplexStructure
import SedenionicHopf.EuclideanWirtinger

/-!
# Finite families of planar slices

Each complex line through a unit vector gives an orthonormal real
two-frame. Compactness of the unit sphere gives a finite family
whose planes approximate every frequency to a fixed relative error.
-/

namespace SedenionicHopf.SliceFrames

open EuclideanWirtinger Metric
open scoped RealInnerProductSpace

noncomputable section

/-- Coordinates on a plane and the recentering identity on each translate. -/
structure Frame (n : ℕ) where
  T : (ℝ × ℝ) →ₗ[ℝ] Source n
  norm_sq : ∀ z, ‖T z‖^2 = z.1^2 + z.2^2
  center : ∀ θ : Source n, ∃ p : ℝ × ℝ, ∀ z : ℝ × ℝ,
    ‖θ + T (z-p)‖^2 = z.1^2 + z.2^2 + ‖θ - T p‖^2

variable {n : ℕ}

private def plane (x : Source n) : (ℝ × ℝ) →ₗ[ℝ] Source n where
  toFun z := z.1 • x + z.2 • (ComplexStructure.canonical n).J x
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a z := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
    smul_add, smul_smul]

private theorem plane_sq (x : Source n) (hx : ‖x‖ = 1) (z : ℝ × ℝ) :
    ‖plane x z‖^2 = z.1^2 + z.2^2 := by
  change ‖z.1 • x + z.2 • (ComplexStructure.canonical n).J x‖^2 = _
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    ComplexStructure.inner_self_J, norm_smul, norm_smul, ComplexStructure.norm_J, hx]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]

private def frame (x : sphere (0 : Source n) 1) : Frame n where
  T := plane x.val
  norm_sq := plane_sq _ (mem_sphere_zero_iff_norm.mp x.property)
  center θ := by
    let y := (ComplexStructure.canonical n).J x.val
    refine ⟨(⟪θ, x.val⟫, ⟪θ, y⟫), fun z => ?_⟩
    have hf := plane_sq x.val (mem_sphere_zero_iff_norm.mp x.property)
    rw [norm_add_sq_real, norm_sub_sq_real, hf, hf]
    simp only [plane, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
      inner_add_right, real_inner_smul_right, y]
    ring

private theorem direction (ξ : Source n) [NeZero n] :
    ∃ x ∈ sphere (0 : Source n) 1, ‖ξ‖ • x = ξ := by
  by_cases h : ξ = 0
  · obtain ⟨x, hx⟩ : (sphere (0 : Source n) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    exact ⟨x, hx, by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨‖ξ‖⁻¹ • ξ, mem_sphere_zero_iff_norm.mpr ?_, smul_inv_smul₀ hp.ne' _⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-- A finite choice of planes works at every scale. -/
theorem cover (n : ℕ) [NeZero n] :
    ∃ s : Finset (Frame n), ∀ ξ : Source n, ∃ a ∈ s, ∃ p : ℝ × ℝ,
      ‖ξ - a.T p‖ ≤ ‖ξ‖ / 100 := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : Source n) 1).elim_nhds_subcover'
    (fun x _ => ball x (1/100)) (fun _ _ => ball_mem_nhds _ (by norm_num))
  refine ⟨s.image frame, fun ξ => ?_⟩
  obtain ⟨x, hx, he⟩ := direction ξ
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
  refine ⟨frame a, Finset.mem_image_of_mem _ ha, (‖ξ‖,0), ?_⟩
  have hT : (frame a).T (‖ξ‖,0) = ‖ξ‖ • a.val := by
    change ‖ξ‖ • a.val + (0:ℝ) • _ = _
    rw [zero_smul, add_zero]
  rw [hT, show ξ - ‖ξ‖ • a.val = ‖ξ‖ • (x - a.val) by rw [smul_sub, he],
    norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  have h := (mem_ball.mp hxa).le
  rw [dist_eq_norm] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end
end SedenionicHopf.SliceFrames
