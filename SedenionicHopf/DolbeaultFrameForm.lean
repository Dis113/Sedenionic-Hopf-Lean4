import SedenionicHopf.DolbeaultDirections
import SedenionicHopf.ProjectiveHolomorphic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The actual closed Dolbeault form of a homogeneous frame

A real smooth nonzero homogeneous representative of a locally holomorphic
projective map has an intrinsic scalar antiholomorphic derivative.  Its
coefficients are computed from the actual real Fréchet derivative, and
closedness follows from the symmetry of that derivative's Hessian.
-/

namespace SedenionicHopf.DolbeaultFrameForm

open Complex Set Filter
open scoped ContDiff Topology
open DolbeaultDerivative ProjectiveHolomorphic

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient of the actual antiholomorphic derivative in the
nonzero homogeneous direction. -/
def frameForm (S : V → E) (x u : V) : ℂ :=
  @inner ℂ E _ (S x) (dbar S x u) / ((‖S x‖ ^ 2 : ℝ) : ℂ)

omit [IsScalarTower ℝ ℂ V] in
/-- Reading off a scalar multiple returns its actual scalar coefficient. -/
theorem frameForm_eq_of_dbar_eq_smul {S : V → E} {x u : V} {a : ℂ}
    (h0 : S x ≠ 0) (hbar : dbar S x u = a • S x) :
    frameForm S x u = a := by
  have hn : ((‖S x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  unfold frameForm
  rw [hbar, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simpa only [Complex.ofReal_pow] using mul_div_cancel_right₀ a hn

/-- Normalization by a fixed linear functional identifies the scalar
relating any two representatives of the same projective point. -/
theorem eq_smul_of_projectivization_eq {v w : E} (hv : v ≠ 0) (hw : w ≠ 0)
    {L : E →L[ℂ] ℂ} (hL : L w = 1)
    (hp : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw) :
    v = L v • w := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mp hp
  have hLa : L v = a := by
    rw [← ha, map_smul, hL, smul_eq_mul, mul_one]
  rw [hLa]
  exact ha.symm

/-- On a neighborhood with a normalized holomorphic representative,
the frame's actual form is the ordinary logarithmic derivative of its
nonzero scalar coefficient. -/
theorem frameForm_eq_logarithmicDbar {S F : V → E} {c : V → ℂ} {x : V}
    (hS : S =ᶠ[𝓝 x] fun y => c y • F y)
    (hc : DifferentiableAt ℝ c x) (hF : DifferentiableAt ℂ F x)
    (h0 : S x ≠ 0) (hc0 : c x ≠ 0) (u : V) :
    frameForm S x u = (c x)⁻¹ * dbar c x u ∧
      dbar S x u = frameForm S x u • S x := by
  have hsx : S x = c x • F x := hS.self_of_nhds
  have hbar : dbar S x u = ((c x)⁻¹ * dbar c x u) • S x := by
    rw [dbar_congr_of_eventuallyEq hS, dbar_smul hc (hF.restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt hF, smul_zero, zero_add, hsx, smul_smul]
    congr 1
    field_simp
  have ha := frameForm_eq_of_dbar_eq_smul h0 hbar
  exact ⟨ha, by simpa only [ha] using hbar⟩

omit [IsScalarTower ℝ ℂ V] in
/-- The actual logarithmic antiholomorphic derivative is closed. -/
theorem logarithmicDbar_closed {c : V → ℂ} {x : V}
    (hc : ContDiffAt ℝ 2 c x) (hc0 : c x ≠ 0) (u w : V) :
    dbar (fun y => (c y)⁻¹ * dbar c y u) x w =
      dbar (fun y => (c y)⁻¹ * dbar c y w) x u := by
  have hcD : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have hi : DifferentiableAt ℝ (fun y => (c y)⁻¹) x := hcD.inv hc0
  have hd (v : V) : DifferentiableAt ℝ (fun y => dbar c y v) x :=
    (hasFDerivAt_dbar hc v).differentiableAt
  have hinv (v : V) : dbar (fun y => (c y)⁻¹) x v =
      dbar c x v * (-(c x ^ 2)⁻¹) := by
    simpa only [smul_eq_mul] using dbar_comp_hasDerivAt hcD (hasDerivAt_inv hc0) v
  have hmul (v q : V) : dbar (fun y => (c y)⁻¹ * dbar c y v) x q =
      (c x)⁻¹ * dbar (fun y => dbar c y v) x q +
        dbar (fun y => (c y)⁻¹) x q * dbar c x v := by
    simpa only [smul_eq_mul] using dbar_smul hi (hd v) q
  rw [hmul u w, hmul w u, hinv w, hinv u, dbar_comm hc u w]
  ring

omit [IsScalarTower ℝ ℂ V] in
/-- The form of a smooth nonvanishing frame is itself smooth. -/
theorem contDiffOn_frameForm {S : V → E} {U : Set V}
    (hU : IsOpen U) (hS : ContDiffOn ℝ ∞ S U)
    (h0 : ∀ x ∈ U, S x ≠ 0) (u : V) :
    ContDiffOn ℝ ∞ (fun x => frameForm S x u) U := by
  have hbar := contDiffOn_dbar hU hS (r := ∞) (by simp) u
  have hnum := hS.inner ℂ hbar
  have hden : ContDiffOn ℝ ∞ (fun y => ((‖S y‖ ^ 2 : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hS.norm_sq ℂ)
  have hn : ∀ x ∈ U, ((‖S x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro x hx
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 x hx))
  simpa only [frameForm, div_eq_mul_inv] using hnum.mul (hden.inv hn)

/-- A normalized local holomorphic representative gives an actual smooth,
nonzero scalar coefficient for the constructed real smooth frame. -/
theorem exists_local_logarithmic_frameForm
    {f : V → Projectivization ℂ E} {S : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hS : ContDiffOn ℝ ∞ S U)
    (h0 : ∀ y ∈ U, S y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (S y) (h0 y hy) = f y)
    (hhol : HasHolomorphicLiftAt f x) :
    ∃ W : Set V, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ c : V → ℂ, ContDiffOn ℝ ∞ c W ∧ (∀ y ∈ W, c y ≠ 0) ∧
        ∀ y ∈ W, ∀ u,
          frameForm S y u = (c y)⁻¹ * dbar c y u ∧
          dbar S y u = frameForm S y u • S y := by
  obtain ⟨W₀, hW₀, hxW₀, F, hF, L, hL, hFrep⟩ :=
    hasHolomorphicLiftAt_iff_normalized.mp hhol
  let W := U ∩ W₀
  have hW : IsOpen W := hU.inter hW₀
  let c : V → ℂ := fun y => L (S y)
  have hc : ContDiffOn ℝ ∞ c W :=
    (L.restrictScalars ℝ).contDiff.comp_contDiffOn (hS.mono inter_subset_left)
  have heq : ∀ y ∈ W, S y = c y • F y := by
    intro y hy
    exact eq_smul_of_projectivization_eq (h0 y hy.1)
      (ne_zero_of_linear_eq_one (hL y hy.2)) (hL y hy.2)
      ((hrep y hy.1).trans (hFrep y hy.2).symm)
  have hc0 : ∀ y ∈ W, c y ≠ 0 := by
    intro y hy hz
    have he := heq y hy
    rw [hz, zero_smul] at he
    exact h0 y hy.1 he
  refine ⟨W, hW, ⟨hx, hxW₀⟩, inter_subset_left, c, hc, hc0, ?_⟩
  intro y hy u
  have hevent : S =ᶠ[𝓝 y] fun z => c z • F z := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact heq z hz
  exact frameForm_eq_logarithmicDbar hevent
    ((hc.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))
    (hF.differentiableAt (hW₀.mem_nhds hy.2)) (h0 y hy.1) (hc0 y hy) u

/-- The actual antiholomorphic derivative of a nonzero homogeneous frame
lies in its own projective line, with the explicit scalar coefficient. -/
theorem dbar_eq_frameForm_smul
    {f : V → Projectivization ℂ E} {S : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hS : ContDiffOn ℝ ∞ S U)
    (h0 : ∀ y ∈ U, S y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (S y) (h0 y hy) = f y)
    (hhol : HasHolomorphicLiftAt f x) (u : V) :
    dbar S x u = frameForm S x u • S x := by
  obtain ⟨W, _, hxW, _, c, _, _, h⟩ :=
    exists_local_logarithmic_frameForm hU hx hS h0 hrep hhol
  exact (h x hxW u).2

/-- The scalar form of an actual smooth frame of a locally holomorphic
projective map is closed under the actual antiholomorphic derivative. -/
theorem frameForm_closed
    {f : V → Projectivization ℂ E} {S : V → E} {U : Set V} {x : V}
    (hU : IsOpen U) (hx : x ∈ U) (hS : ContDiffOn ℝ ∞ S U)
    (h0 : ∀ y ∈ U, S y ≠ 0)
    (hrep : ∀ y (hy : y ∈ U), Projectivization.mk ℂ (S y) (h0 y hy) = f y)
    (hhol : HasHolomorphicLiftAt f x) (u w : V) :
    dbar (fun y => frameForm S y u) x w =
      dbar (fun y => frameForm S y w) x u := by
  obtain ⟨W, hW, hxW, _, c, hc, hc0, h⟩ :=
    exists_local_logarithmic_frameForm hU hx hS h0 hrep hhol
  have hevent (v : V) : (fun y => frameForm S y v) =ᶠ[𝓝 x]
      (fun y => (c y)⁻¹ * dbar c y v) := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact (h y hy v).1
  rw [dbar_congr_of_eventuallyEq (hevent u), dbar_congr_of_eventuallyEq (hevent w)]
  exact logarithmicDbar_closed
    ((hc.contDiffAt (hW.mem_nhds hxW)).of_le (by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hc0 x hxW) u w

end
end SedenionicHopf.DolbeaultFrameForm
