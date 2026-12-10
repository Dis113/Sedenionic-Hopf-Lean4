import SedenionicHopf.DolbeaultPolydisk
import SedenionicHopf.DolbeaultFrameForm
import SedenionicHopf.FiniteDimensionalHolomorphic

/-!
# Holomorphic homogeneous frames from the actual closed frame form

The scalar potential is constructed by the proved finite Cauchy--Green
iteration.  Exponential rescaling of the supplied real smooth frame then
has vanishing actual antiholomorphic derivative and is holomorphic.
-/

namespace SedenionicHopf.GlobalProjectiveLiftSpace

open Complex Set
open scoped ContDiff Topology
open CauchyPolydisk DolbeaultCoordinates DolbeaultDerivative DolbeaultFrameForm
  ProjectiveHolomorphic

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A real smooth nonzero frame of an actually locally holomorphic
projective map yields a constructed analytic nonzero frame on every
strictly smaller polydisk. The scalar potential is not assumed. -/
theorem exists_analytic_lift_on_smaller_polydisk {n : ℕ} {r R : ℝ} (hrR : r < R)
    {f : Space n → Projectivization ℂ E} {S : Space n → E}
    (hS : ContDiffOn ℝ ∞ S (polydisk n R))
    (h0 : ∀ x ∈ polydisk n R, S x ≠ 0)
    (hrep : ∀ x (hx : x ∈ polydisk n R), Projectivization.mk ℂ (S x) (h0 x hx) = f x)
    (hhol : ∀ x ∈ polydisk n R, HasHolomorphicLiftAt f x) :
    ∃ G : Space n → E, AnalyticOnNhd ℂ G (polydisk n r) ∧
      ∃ hG : ∀ x ∈ polydisk n r, G x ≠ 0,
        ∀ x (hx : x ∈ polydisk n r), Projectivization.mk ℂ (G x) (hG x hx) = f x := by
  have hRopen := CauchyPolydiskAnalytic.isOpen_polydisk n R
  have hropen := CauchyPolydiskAnalytic.isOpen_polydisk n r
  have hsub : polydisk n r ⊆ polydisk n R := fun x hx j => (hx j).trans hrR
  let α : Fin n → Space n → ℂ := fun j x => frameForm S x (coordinateDirection j)
  have hα : ∀ j, ContDiffOn ℝ ∞ (α j) (polydisk n R) :=
    fun j => contDiffOn_frameForm hRopen hS h0 (coordinateDirection j)
  have hclosed : ∀ i j x, x ∈ polydisk n R →
      dbar (α i) x (coordinateDirection j) = dbar (α j) x (coordinateDirection i) := by
    intro i j x hx
    exact frameForm_closed hRopen hx hS h0 hrep (hhol x hx)
      (coordinateDirection i) (coordinateDirection j)
  obtain ⟨u, hu, husol⟩ := DolbeaultPolydisk.exists_potential hrR α hα hclosed
  let G : Space n → E := fun x => Complex.exp (-u x) • S x
  have hGD : DifferentiableOn ℂ G (polydisk n r) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_exp_neg_smul_of_basis (Pi.basisFun ℂ (Fin n))
      ((hS.contDiffAt (hRopen.mem_nhds (hsub hx))).differentiableAt (by simp))
      ((hu.contDiffAt (hropen.mem_nhds hx)).differentiableAt (by simp))
    intro j
    rw [← coordinateDirection_eq_basis j, husol j x hx]
    exact dbar_eq_frameForm_smul hRopen (hsub hx) hS h0 hrep
      (hhol x (hsub hx)) (coordinateDirection j)
  have hG0 : ∀ x ∈ polydisk n r, G x ≠ 0 := by
    intro x hx
    exact smul_ne_zero (Complex.exp_ne_zero _) (h0 x (hsub hx))
  refine ⟨G, FiniteDimensionalHolomorphic.analyticOnNhd_of_differentiableOn hropen hGD,
    hG0, ?_⟩
  intro x hx
  calc
    Projectivization.mk ℂ (G x) (hG0 x hx) =
        Projectivization.mk ℂ (S x) (h0 x (hsub hx)) := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨Complex.exp (-u x), rfl⟩
    _ = f x := hrep x (hsub hx)

end
end SedenionicHopf.GlobalProjectiveLiftSpace
