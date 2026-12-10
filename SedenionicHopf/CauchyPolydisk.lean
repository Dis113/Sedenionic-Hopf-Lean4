import SedenionicHopf.CauchyProjection
import SedenionicHopf.CauchyParameter
import SedenionicHopf.CauchyInteriorError
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual iterated Cauchy projection on a polydisk

The operator below is a literal recursion of one-variable boundary Cauchy
integrals. Coordinate bounds refer to the displayed polydisk; the final
Euclidean wrapper uses the usual complex Euclidean space.
-/

namespace SedenionicHopf.CauchyPolydisk

open Complex Metric Set
open scoped Topology

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℂ

/-- The closed coordinate polydisk, with the same radius in each coordinate. -/
def closedPolydisk (n : ℕ) (R : ℝ) : Set (Space n) :=
  {z | ∀ j, ‖z j‖ ≤ R}

/-- The open coordinate polydisk. -/
def polydisk (n : ℕ) (R : ℝ) : Set (Space n) :=
  {z | ∀ j, ‖z j‖ < R}

@[simp]
theorem mem_closedPolydisk_cons {n : ℕ} {R : ℝ} {a : ℂ} {z : Space n} :
    Fin.cons a z ∈ closedPolydisk (n + 1) R ↔
      ‖a‖ ≤ R ∧ z ∈ closedPolydisk n R := by
  simp [closedPolydisk, Fin.forall_fin_succ]

@[simp]
theorem mem_polydisk_cons {n : ℕ} {R : ℝ} {a : ℂ} {z : Space n} :
    Fin.cons a z ∈ polydisk (n + 1) R ↔
      ‖a‖ < R ∧ z ∈ polydisk n R := by
  simp [polydisk, Fin.forall_fin_succ]

theorem closedPolydisk_mono {n : ℕ} {r R : ℝ} (h : r ≤ R) :
    closedPolydisk n r ⊆ closedPolydisk n R :=
  fun _ hz j => (hz j).trans h

theorem polydisk_subset_closedPolydisk (n : ℕ) (R : ℝ) :
    polydisk n R ⊆ closedPolydisk n R :=
  fun _ hz j => (hz j).le

theorem tail_mem_closedPolydisk {n : ℕ} {R : ℝ} {z : Space (n + 1)}
    (hz : z ∈ closedPolydisk (n + 1) R) :
    Fin.tail z ∈ closedPolydisk n R :=
  fun j => hz j.succ

theorem tail_mem_polydisk {n : ℕ} {R : ℝ} {z : Space (n + 1)}
    (hz : z ∈ polydisk (n + 1) R) :
    Fin.tail z ∈ polydisk n R :=
  fun j => hz j.succ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Iterate the actual boundary projection in all coordinates. The first
coordinate is the outermost integral. No output approximation or
holomorphicity is part of this definition. -/
def projection : (n : ℕ) → ℝ → (Space n → E) → Space n → E
  | 0, _, f, z => f z
  | n + 1, R, f, z =>
      CauchyProjection.projection R
        (fun ζ => projection n R (fun w => f (Fin.cons ζ w)) (Fin.tail z)) (z 0)

@[simp]
theorem projection_zero_dim (R : ℝ) (f : Space 0 → E) (z : Space 0) :
    projection 0 R f z = f z := rfl

theorem projection_succ (n : ℕ) (R : ℝ) (f : Space (n + 1) → E)
    (z : Space (n + 1)) :
    projection (n + 1) R f z =
      CauchyProjection.projection R
        (fun ζ => projection n R (fun w => f (Fin.cons ζ w)) (Fin.tail z)) (z 0) := rfl

/-- Each radius-`2R` projection has norm bound two on radius `R`.
Iteration gives the explicit factor `2^n`, independent of the target. -/
theorem norm_projection_two_mul_le (n : ℕ) {R M : ℝ} {f : Space n → E}
    (hR : 0 < R) (hBound : ∀ w ∈ closedPolydisk n (2 * R), ‖f w‖ ≤ M)
    {z : Space n} (hz : z ∈ closedPolydisk n R) :
    ‖projection n (2 * R) f z‖ ≤ (2 : ℝ) ^ n * M := by
  induction n with
  | zero =>
      simpa only [projection_zero_dim, pow_zero, one_mul] using
        hBound z (closedPolydisk_mono (by linarith : R ≤ 2 * R) hz)
  | succ n ih =>
      rw [projection_succ]
      have h := CauchyProjection.norm_projection_two_mul_le hR (hz 0)
        (fun ζ hζ => ih (f := fun w => f (Fin.cons ζ w))
          (fun w hw => hBound (Fin.cons ζ w)
            (mem_closedPolydisk_cons.mpr
              ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hζ), hw⟩))
          (tail_mem_closedPolydisk hz))
      calc
        _ ≤ 2 * ((2 : ℝ) ^ n * M) := h
        _ = (2 : ℝ) ^ (n + 1) * M := by rw [pow_succ]; ring

/-- Joint continuity of the actual finite iteration, including arbitrary
continuous external parameters. No holomorphic input is required. -/
theorem continuousOn_projection_joint (n : ℕ) {X : Type*} [TopologicalSpace X]
    {A : Set X} {R : ℝ} {F : X → Space n → E} (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : X × Space n => F p.1 p.2)
      (A ×ˢ closedPolydisk n R)) :
    ContinuousOn (fun p : X × Space n => projection n R (F p.1) p.2)
      (A ×ˢ polydisk n R) := by
  induction n generalizing X with
  | zero =>
      exact hF.mono (prod_mono subset_rfl (polydisk_subset_closedPolydisk 0 R))
  | succ n ih =>
      let G : (X × ℂ) → Space n → E := fun a w => F a.1 (Fin.cons a.2 w)
      have hcons : Continuous (fun p : (X × ℂ) × Space n =>
          (Fin.cons p.1.2 p.2 : Space (n + 1))) := by
        apply continuous_pi
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using (continuous_snd.comp continuous_fst :
            Continuous (fun p : (X × ℂ) × Space n => p.1.2))
        · simpa using ((continuous_apply j).comp continuous_snd :
            Continuous (fun p : (X × ℂ) × Space n => p.2 j))
      have hG : ContinuousOn (fun p : (X × ℂ) × Space n => G p.1 p.2)
          ((A ×ˢ sphere (0 : ℂ) R) ×ˢ closedPolydisk n R) := by
        apply hF.comp (f := fun p : (X × ℂ) × Space n =>
          (p.1.1, Fin.cons p.1.2 p.2))
            (continuous_fst.fst.prodMk hcons).continuousOn
        intro p hp
        exact ⟨hp.1.1, mem_closedPolydisk_cons.mpr
          ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hp.1.2), hp.2⟩⟩
      have hinner := ih (X := X × ℂ) (A := A ×ˢ sphere (0 : ℂ) R) (F := G) hG
      let K : (X × Space n) → ℂ → E := fun a ζ =>
        projection n R (fun w => F a.1 (Fin.cons ζ w)) a.2
      have hK : ContinuousOn (fun p : (X × Space n) × ℂ => K p.1 p.2)
          ((A ×ˢ polydisk n R) ×ˢ sphere (0 : ℂ) R) := by
        apply hinner.comp (f := fun p : (X × Space n) × ℂ => ((p.1.1, p.2), p.1.2))
          (by fun_prop)
        intro p hp
        exact ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩
      have houter := CauchyParameter.continuousOn_projection_joint hR hK
      exact houter.comp (f := fun p : X × Space (n + 1) =>
        ((p.1, Fin.tail p.2), p.2 0))
        (by fun_prop)
        (fun p hp => ⟨⟨hp.1, tail_mem_polydisk hp.2⟩,
          by simpa only [mem_ball, dist_zero_right] using hp.2 0⟩)

/-- Continuity of the iterated projection for a continuous input on the
closed polydisk. -/
theorem continuousOn_projection (n : ℕ) {R : ℝ} {f : Space n → E}
    (hR : 0 ≤ R) (hf : ContinuousOn f (closedPolydisk n R)) :
    ContinuousOn (projection n R f) (polydisk n R) := by
  have h := continuousOn_projection_joint n (X := Unit) (A := univ)
    (F := fun _ => f) hR
    (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  exact h.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨mem_univ (), hz⟩)

private theorem contDiff_cons_left {n : ℕ} (z : Space n) :
    ContDiff ℝ 1 (fun ζ : ℂ => (Fin.cons ζ z : Space (n + 1))) := by
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using (contDiff_id : ContDiff ℝ 1 (fun ζ : ℂ => ζ))
  · simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => z j))

private theorem contDiff_cons_right {n : ℕ} (ζ : ℂ) :
    ContDiff ℝ 1 (fun z : Space n => (Fin.cons ζ z : Space (n + 1))) := by
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Space n => ζ))
  · simpa using (contDiff_apply ℝ ℂ j : ContDiff ℝ 1 (fun z : Space n => z j))

private theorem projection_sub {S : ℝ} {a b : ℂ → E} {z : ℂ}
    (ha : ContinuousOn a (sphere 0 S)) (hb : ContinuousOn b (sphere 0 S))
    (hz : z ∈ ball (0 : ℂ) S) :
    CauchyProjection.projection S (fun ζ => a ζ - b ζ) z =
      CauchyProjection.projection S a z - CauchyProjection.projection S b z := by
  have hS : 0 ≤ S := (dist_nonneg : 0 ≤ dist z 0).trans (mem_ball.mp hz).le
  have hkernel : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 S) := by
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro ζ hζ hzero
    have heq : ζ = z := sub_eq_zero.mp hzero
    subst ζ
    exact (ne_of_lt (mem_ball.mp hz)) (mem_sphere.mp hζ)
  simp only [CauchyProjection.projection, smul_sub]
  rw [circleIntegral.integral_sub ((hkernel.smul ha).circleIntegrable hS)
    ((hkernel.smul hb).circleIntegrable hS), smul_sub]

variable [CompleteSpace E]

/-- A bound on the actual antiholomorphic derivative in every coordinate
gives an explicit approximation by the iterated projection. The error
recursion is `E_(n+1) ≤ 4Rε + 2 E_n`, so the factor is `2^n - 1`.
All input regularity and integration domains are actual open neighborhoods
and coordinate polydisks. -/
theorem norm_projection_two_mul_sub_le (n : ℕ) {U : Set (Space n)}
    (hU : IsOpen U) {f : Space n → E} (hf : ContDiffOn ℝ 1 f U) {R ε : ℝ}
    (hR : 0 < R) (hpoly : closedPolydisk n (2 * R) ⊆ U)
    (hbar : ∀ w ∈ closedPolydisk n (2 * R), ∀ j : Fin n,
      ‖CauchyProjectionError.barDerivative
        (fun ζ => f (Function.update w j ζ)) (w j)‖ ≤ ε)
    {z : Space n} (hz : z ∈ closedPolydisk n R) :
    ‖projection n (2 * R) f z - f z‖ ≤ 4 * R * ((2 : ℝ) ^ n - 1) * ε := by
  induction n with
  | zero => simp [projection]
  | succ n ih =>
      have hR2 : 0 ≤ 2 * R := by positivity
      have ht : Fin.tail z ∈ closedPolydisk n R := tail_mem_closedPolydisk hz
      have ht2 : Fin.tail z ∈ closedPolydisk n (2 * R) :=
        closedPolydisk_mono (by linarith : R ≤ 2 * R) ht
      have hti : Fin.tail z ∈ polydisk n (2 * R) := by
        intro j
        exact (ht j).trans_lt (by linarith)
      let a : ℂ → E := fun ζ => f (Fin.cons ζ (Fin.tail z))
      let b : ℂ → E := fun ζ =>
        projection n (2 * R) (fun w => f (Fin.cons ζ w)) (Fin.tail z)
      let Ua : Set ℂ := (fun ζ => (Fin.cons ζ (Fin.tail z) : Space (n + 1))) ⁻¹' U
      have hUa : IsOpen Ua := hU.preimage (contDiff_cons_left (Fin.tail z)).continuous
      have ha : ContDiffOn ℝ 1 a Ua :=
        hf.comp (contDiff_cons_left (Fin.tail z)).contDiffOn (fun _ hx => hx)
      have hpa : closedBall (0 : ℂ) (2 * R) ⊆ Ua := by
        intro ζ hζ
        exact hpoly (mem_closedPolydisk_cons.mpr
          ⟨by simpa only [mem_closedBall, dist_zero_right] using hζ, ht2⟩)
      have hba : ∀ ζ ∈ closedBall (0 : ℂ) (2 * R),
          ‖CauchyProjectionError.barDerivative a ζ‖ ≤ ε := by
        intro ζ hζ
        have hmem : Fin.cons ζ (Fin.tail z) ∈ closedPolydisk (n + 1) (2 * R) :=
          mem_closedPolydisk_cons.mpr
            ⟨by simpa only [mem_closedBall, dist_zero_right] using hζ, ht2⟩
        simpa only [a, Fin.update_cons_zero, Fin.cons_zero] using
          hbar (Fin.cons ζ (Fin.tail z)) hmem 0
      have hlocal := CauchyInteriorError.norm_projection_two_mul_sub_le
        hUa ha hR hpa hba (hz 0)
      have hfamily : ContinuousOn
          (fun p : ℂ × Space n => f (Fin.cons p.1 p.2))
          (sphere (0 : ℂ) (2 * R) ×ˢ closedPolydisk n (2 * R)) := by
        have hcons : Continuous (fun p : ℂ × Space n =>
            (Fin.cons p.1 p.2 : Space (n + 1))) := by
          apply continuous_pi
          intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · simpa using (continuous_fst : Continuous (fun p : ℂ × Space n => p.1))
          · simpa using ((continuous_apply j).comp continuous_snd :
              Continuous (fun p : ℂ × Space n => p.2 j))
        apply hf.continuousOn.comp hcons.continuousOn
        intro p hp
        exact hpoly (mem_closedPolydisk_cons.mpr
          ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hp.1), hp.2⟩)
      have hb : ContinuousOn b (sphere (0 : ℂ) (2 * R)) :=
        (continuousOn_projection_joint n (X := ℂ)
          (A := sphere (0 : ℂ) (2 * R))
          (F := fun ζ w => f (Fin.cons ζ w)) hR2 hfamily).comp
          (continuous_id.prodMk continuous_const).continuousOn (fun _ hζ => ⟨hζ, hti⟩)
      have hac : ContinuousOn a (sphere (0 : ℂ) (2 * R)) :=
        ha.continuousOn.mono (sphere_subset_closedBall.trans hpa)
      have htailbound : ∀ ζ ∈ sphere (0 : ℂ) (2 * R),
          ‖b ζ - a ζ‖ ≤ 4 * R * ((2 : ℝ) ^ n - 1) * ε := by
        intro ζ hζ
        let Ut : Set (Space n) := (fun w => (Fin.cons ζ w : Space (n + 1))) ⁻¹' U
        have hUt : IsOpen Ut := hU.preimage (contDiff_cons_right ζ).continuous
        have hft : ContDiffOn ℝ 1 (fun w => f (Fin.cons ζ w)) Ut :=
          hf.comp (contDiff_cons_right ζ).contDiffOn (fun _ hx => hx)
        have hpt : closedPolydisk n (2 * R) ⊆ Ut := by
          intro w hw
          exact hpoly (mem_closedPolydisk_cons.mpr
            ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hζ), hw⟩)
        have hbt : ∀ w ∈ closedPolydisk n (2 * R), ∀ j : Fin n,
            ‖CauchyProjectionError.barDerivative
              (fun ξ => f (Fin.cons ζ (Function.update w j ξ))) (w j)‖ ≤ ε := by
          intro w hw j
          have hmem : Fin.cons ζ w ∈ closedPolydisk (n + 1) (2 * R) :=
            mem_closedPolydisk_cons.mpr
              ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hζ), hw⟩
          simpa only [Fin.cons_update, Fin.cons_succ] using hbar (Fin.cons ζ w) hmem j.succ
        exact ih hUt hft hpt hbt ht
      have hcompare :
          ‖CauchyProjection.projection (2 * R) b (z 0) -
              CauchyProjection.projection (2 * R) a (z 0)‖ ≤
            2 * (4 * R * ((2 : ℝ) ^ n - 1) * ε) := by
        rw [← projection_sub hb hac (by
          simpa only [mem_ball, dist_zero_right] using (hz 0).trans_lt (by linarith : R < 2 * R))]
        exact CauchyProjection.norm_projection_two_mul_le hR (hz 0) htailbound
      calc
        ‖projection (n + 1) (2 * R) f z - f z‖ =
            ‖CauchyProjection.projection (2 * R) b (z 0) - a (z 0)‖ := by
          simp only [projection_succ, a, b, Fin.cons_self_tail]
        _ ≤ ‖CauchyProjection.projection (2 * R) b (z 0) -
                CauchyProjection.projection (2 * R) a (z 0)‖ +
            ‖CauchyProjection.projection (2 * R) a (z 0) - a (z 0)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * (4 * R * ((2 : ℝ) ^ n - 1) * ε) + 4 * R * ε :=
          add_le_add hcompare hlocal
        _ = 4 * R * ((2 : ℝ) ^ (n + 1) - 1) * ε := by rw [pow_succ]; ring

/-- The same literal projection on standard complex Euclidean space.
Only the coordinate presentation is changed; the Euclidean norm is retained. -/
def euclideanProjection (n : ℕ) (R : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → E) (z : EuclideanSpace ℂ (Fin n)) : E :=
  projection n R (fun w => f ((EuclideanSpace.equiv (Fin n) ℂ).symm w))
    ((EuclideanSpace.equiv (Fin n) ℂ) z)

end
end SedenionicHopf.CauchyPolydisk
