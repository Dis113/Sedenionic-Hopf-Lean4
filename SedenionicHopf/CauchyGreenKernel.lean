import SedenionicHopf.CompactDolbeaultIntegral
import SedenionicHopf.CauchyInteriorError

/-!
# A nonsingular radial form of the Cauchy--Green kernel

The circle point stays separate from every interior evaluation point.
Consequently this representation has smooth parameter kernels. Its
antiholomorphic derivative is a radial derivative plus a tangential
derivative, which can later be integrated by the fundamental theorem of
calculus.
-/

namespace SedenionicHopf.CauchyGreenKernel

open Complex Set Metric
open scoped ComplexConjugate ContDiff Topology
open DolbeaultDerivative

noncomputable section

/-- Contract a boundary circle to the evaluation point. -/
def sweep (z : ℂ) (R t θ : ℝ) : ℂ :=
  z + t • (circleMap 0 R θ - z)

/-- The kernel in terms of an arbitrary boundary point. -/
def kernelAt (ζ z : ℂ) : ℂ :=
  ζ / (2 * (ζ - z)) * conj (ζ - z) + conj ζ / 2

/-- The fixed-circle radial Cauchy--Green kernel. -/
def kernel (R : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  kernelAt (circleMap 0 R θ) z

theorem circle_sub_ne_zero {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) (θ : ℝ) :
    circleMap 0 R θ - z ≠ 0 := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_ball.mp hz).le
  intro heq
  have hsame : circleMap 0 R θ = z := sub_eq_zero.mp heq
  have hs : z ∈ sphere (0 : ℂ) R := hsame ▸ circleMap_mem_sphere 0 hR θ
  exact (ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp hs)

theorem sweep_mem_closedBall {R : ℝ} {z : ℂ}
    (hz : z ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    sweep z R t θ ∈ closedBall 0 R := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist z 0).trans (mem_closedBall.mp hz)
  have hcircle : circleMap 0 R θ ∈ closedBall (0 : ℂ) R :=
    sphere_subset_closedBall (circleMap_mem_sphere _ hR _)
  have h := (convex_closedBall (0 : ℂ) R) hz hcircle
    (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring : 1 - t + t = 1)
  convert h using 1
  simp only [sweep]
  module

/-- The kernel is smooth away from its genuine denominator zero set. -/
theorem contDiffOn_kernelAt (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun p : ℂ × ℂ => kernelAt p.1 p.2)
      {p : ℂ × ℂ | p.1 - p.2 ≠ 0} := by
  have hq : ContDiff ℝ k (fun p : ℂ × ℂ => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hcq : ContDiff ℝ k (fun p : ℂ × ℂ => conj (p.1 - p.2)) :=
    conjCLE.contDiff.comp hq
  have hcζ : ContDiff ℝ k (fun p : ℂ × ℂ => conj p.1) :=
    conjCLE.contDiff.comp contDiff_fst
  have hA : ContDiffOn ℝ k (fun p : ℂ × ℂ => p.1 / (2 * (p.1 - p.2)))
      {p : ℂ × ℂ | p.1 - p.2 ≠ 0} := by
    have hn : ContDiffOn ℝ k (fun p : ℂ × ℂ => p.1)
        {p : ℂ × ℂ | p.1 - p.2 ≠ 0} := contDiff_fst.contDiffOn
    have hd : ContDiffOn ℝ k (fun p : ℂ × ℂ => (2 : ℂ) * (p.1 - p.2))
        {p : ℂ × ℂ | p.1 - p.2 ≠ 0} := (contDiff_const.mul hq).contDiffOn
    simpa only [div_eq_mul_inv] using
      hn.mul (hd.inv (fun p hp => mul_ne_zero (by norm_num) hp))
  exact (hA.mul hcq.contDiffOn).add
      (hcζ.contDiffOn.div_const 2)

/-- Actual antiholomorphic differentiation of the kernel. -/
theorem dbar_kernelAt {ζ z : ℂ} (hq : ζ - z ≠ 0) :
    dbar (kernelAt ζ) z 1 = -(ζ / (2 * (ζ - z))) := by
  let A : ℂ → ℂ := fun w => ζ / (2 * (ζ - w))
  have hA : DifferentiableAt ℂ A z :=
    (differentiableAt_const ζ).div ((differentiableAt_const 2).mul
      ((differentiableAt_const ζ).sub differentiableAt_id)) (mul_ne_zero (by norm_num) hq)
  have hqD : HasFDerivAt (fun w : ℂ => conj (ζ - w))
      (conjCLE.toContinuousLinearMap.comp (-(1 : ℂ →L[ℝ] ℂ))) z := by
    simpa only [Function.comp_def, zero_sub] using conjCLE.hasFDerivAt.comp z
      ((hasFDerivAt_const ζ z).sub (hasFDerivAt_id z))
  have hqbar : dbar (fun w : ℂ => conj (ζ - w)) z 1 = -1 := by
    rw [dbar_apply, hqD.fderiv]
    norm_num [Complex.I_sq]
  have hprod := dbar_smul (hA.restrictScalars ℝ) hqD.differentiableAt (1 : ℂ)
  have hconst : dbar (fun _ : ℂ => conj ζ / 2) z 1 = 0 :=
    dbar_eq_zero_of_differentiableAt (differentiableAt_const _) 1
  change dbar (fun w => A w • conj (ζ - w) + conj ζ / 2) z 1 = -A z
  rw [dbar_add ((hA.restrictScalars ℝ).smul hqD.differentiableAt)
    (differentiableAt_const _), hprod, hconst,
    dbar_eq_zero_of_differentiableAt hA 1, hqbar]
  simp

/-- Actual antiholomorphic differentiation under real affine contraction. -/
theorem dbar_sweep {α : ℂ → ℂ} {z : ℂ} {R t θ : ℝ}
    (hα : DifferentiableAt ℝ α (sweep z R t θ)) :
    dbar (fun w => α (sweep w R t θ)) z 1 =
      (1 - t) • dbar α (sweep z R t θ) 1 := by
  have hs : HasFDerivAt (fun w : ℂ => sweep w R t θ)
      ((1 - t) • (1 : ℂ →L[ℝ] ℂ)) z := by
    have hraw := (hasFDerivAt_id (𝕜 := ℝ) z).add
      (((hasFDerivAt_const (circleMap 0 R θ) z).sub (hasFDerivAt_id z)).const_smul t)
    have he : (1 : ℂ →L[ℝ] ℂ) + t • (0 - 1) = (1 - t) • (1 : ℂ →L[ℝ] ℂ) := by
      module
    change HasFDerivAt (fun w : ℂ => sweep w R t θ)
      ((1 : ℂ →L[ℝ] ℂ) + t • (0 - 1)) z at hraw
    rw [he] at hraw
    exact hraw
  have hd := hα.hasFDerivAt.comp z hs
  have he : fderiv ℝ (fun w => α (sweep w R t θ)) z =
      (fderiv ℝ α (sweep z R t θ)).comp ((1 - t) • (1 : ℂ →L[ℝ] ℂ)) := hd.fderiv
  rw [dbar_apply, he, dbar_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_smul]
  module

private theorem real_linear_decomposition (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = w / 2 * (L 1 - I * L I) + conj w / 2 * (L 1 + I * L I) := by
  have hw : w = w.re • (1 : ℂ) + w.im • I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- The algebraic radial/tangential decomposition for any actual real
continuous linear derivative. -/
theorem radial_tangential_identity (L : ℂ →L[ℝ] ℂ) {ζ q : ℂ} (hq : q ≠ 0) :
    (ζ / (2 * q) * conj q + conj ζ / 2) *
        ((2 : ℂ)⁻¹ * (L 1 + I * L I)) =
      ζ / (2 * q) * L q + I / 2 * L (I * ζ) := by
  rw [real_linear_decomposition L q, real_linear_decomposition L (I * ζ)]
  simp only [map_mul, Complex.conj_I]
  field_simp [hq]
  ring_nf
  norm_num [Complex.I_sq, pow_succ]
  ring

/-- The actual derivative of the radial kernel times the swept input. -/
theorem dbar_integrand {α : ℂ → ℂ} {z : ℂ} {R t θ : ℝ}
    (hq : circleMap 0 R θ - z ≠ 0)
    (hα : DifferentiableAt ℝ α (sweep z R t θ)) :
    dbar (fun w => kernel R w θ * α (sweep w R t θ)) z 1 =
      -(circleMap 0 R θ / (2 * (circleMap 0 R θ - z))) * α (sweep z R t θ) +
      kernel R z θ * ((1 - t : ℝ) : ℂ) * dbar α (sweep z R t θ) 1 := by
  have hk : DifferentiableAt ℝ (fun w => kernel R w θ) z := by
    have hopen : IsOpen {p : ℂ × ℂ | p.1 - p.2 ≠ 0} :=
      (isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).preimage (continuous_fst.sub continuous_snd)
    have h : DifferentiableAt ℝ (fun p : ℂ × ℂ => kernelAt p.1 p.2)
        (circleMap 0 R θ, z) :=
      ((contDiffOn_kernelAt 1).differentiableOn (by norm_num)).differentiableAt
        (hopen.mem_nhds hq)
    exact h.comp z ((differentiableAt_const _).prodMk differentiableAt_id)
  have hs : DifferentiableAt ℝ (fun w => α (sweep w R t θ)) z :=
    hα.comp z (by unfold sweep; fun_prop)
  have hp := dbar_smul hk hs (1 : ℂ)
  change dbar (fun w => kernel R w θ • α (sweep w R t θ)) z 1 = _
  rw [hp, dbar_sweep hα, show dbar (fun w => kernel R w θ) z 1 =
    -(circleMap 0 R θ / (2 * (circleMap 0 R θ - z))) from dbar_kernelAt hq]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

end
end SedenionicHopf.CauchyGreenKernel
