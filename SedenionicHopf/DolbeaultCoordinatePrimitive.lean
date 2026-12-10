import SedenionicHopf.DolbeaultCoordinates
import SedenionicHopf.CauchyGreenInverse
import SedenionicHopf.CauchyGreenParameter

/-!
# Actual coordinate Cauchy--Green primitives on nested polydisks

Each step integrates one coordinate on a fixed circle, with all remaining
coordinates as genuine parameters.  Smoothness, the right inverse identity,
and preservation of previously vanishing antiholomorphic derivatives follow
from the proved scalar operator and its parameter differentiation theorem.
-/

namespace SedenionicHopf.DolbeaultCoordinatePrimitive

open Complex Set Metric
open scoped ContDiff Topology
open CauchyPolydisk DolbeaultCoordinates DolbeaultDerivative
  CauchyGreenRegularity CauchyGreenParameter

noncomputable section

/-- Apply the literal scalar Cauchy--Green primitive in one coordinate. -/
def coordinatePrimitive {n : ℕ} (r : ℝ) (j : Fin n) (a : Space n → ℂ) (z : Space n) : ℂ :=
  primitive r (fun ζ => a (Function.update z j ζ)) (z j)

private def jointDomain {n : ℕ} (j : Fin n) (r R : ℝ) : Set (Space n × ℂ) :=
  (updateCLM j) ⁻¹' mixedPolydisk n j.val r R

private theorem isOpen_jointDomain {n : ℕ} (j : Fin n) (r R : ℝ) :
    IsOpen (jointDomain j r R) :=
  (isOpen_mixedPolydisk n j.val r R).preimage (updateCLM j).continuous

private theorem contDiffOn_jointInput {n : ℕ} {r R : ℝ} (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R)) :
    ContDiffOn ℝ ∞ (fun p : Space n × ℂ => a (Function.update p.1 j p.2))
      (jointDomain j r R) :=
  ha.comp ((updateCLM j).contDiff.restrict_scalars ℝ).contDiffOn (fun _ hp => hp)

private theorem jointDomain_subset {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n) :
    mixedPolydisk n (j.val + 1) r R ×ˢ closedBall (0 : ℂ) r ⊆ jointDomain j r R := by
  intro p hp
  exact update_mem_previous_mixedPolydisk hrR j hp.1 hp.2

private theorem contDiffOn_jointPrimitive {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R)) :
    ContDiffOn ℝ ∞
      (fun p : Space n × ℂ => primitive r (fun ζ => a (Function.update p.1 j ζ)) p.2)
      (mixedPolydisk n (j.val + 1) r R ×ˢ ball (0 : ℂ) r) :=
  contDiffOn_primitive_joint (V := Space n)
    (U := mixedPolydisk n (j.val + 1) r R) (W := jointDomain j r R)
    (R := r) (F := fun p : Space n × ℂ => a (Function.update p.1 j p.2))
    (isOpen_mixedPolydisk _ _ _ _) (isOpen_jointDomain j r R)
    (contDiffOn_jointInput j ha) (jointDomain_subset hrR j)

/-- A coordinate primitive is genuinely smooth on the next mixed polydisk. -/
theorem contDiffOn_coordinatePrimitive {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R)) :
    ContDiffOn ℝ ∞ (coordinatePrimitive r j a) (mixedPolydisk n (j.val + 1) r R) := by
  have hm : ContDiffOn ℝ ∞ (fun z : Space n => (z, z j))
      (mixedPolydisk n (j.val + 1) r R) := by fun_prop
  exact (contDiffOn_jointPrimitive hrR j ha).comp (f := fun z : Space n => (z, z j)) hm
    (fun z hz => ⟨hz, coordinate_mem_ball_of_mixed j hz⟩)

private def lineDomain {n : ℕ} (j : Fin n) (r R : ℝ) (z : Space n) : Set ℂ :=
  (fun ζ => Function.update z j ζ) ⁻¹' mixedPolydisk n j.val r R

private theorem contDiff_lineUpdate {n : ℕ} (j : Fin n) (z : Space n) :
    ContDiff ℝ ∞ (fun ζ : ℂ => Function.update z j ζ) := by
  exact ((updateCLM j).contDiff.restrict_scalars ℝ).comp
    (contDiff_const.prodMk contDiff_id)

private theorem isOpen_lineDomain {n : ℕ} (j : Fin n) (r R : ℝ) (z : Space n) :
    IsOpen (lineDomain j r R z) :=
  (isOpen_mixedPolydisk n j.val r R).preimage (contDiff_lineUpdate j z).continuous

private theorem contDiffOn_lineInput {n : ℕ} {r R : ℝ} (j : Fin n) (z : Space n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R)) :
    ContDiffOn ℝ ∞ (fun ζ => a (Function.update z j ζ)) (lineDomain j r R z) :=
  ha.comp (contDiff_lineUpdate j z).contDiffOn (fun _ hp => hp)

private theorem contDiffOn_frozenPrimitive {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R))
    {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R) :
    ContDiffOn ℝ ∞ (primitive r (fun ζ => a (Function.update z j ζ))) (ball (0 : ℂ) r) :=
  contDiffOn_primitive (isOpen_lineDomain j r R z) (contDiffOn_lineInput j z ha)
    (fun _ hζ => update_mem_previous_mixedPolydisk hrR j hz hζ)

/-- The actual coordinate primitive is a right inverse in the coordinate
being processed, on the next mixed domain. -/
theorem dbar_coordinatePrimitive_same {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R))
    {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R) :
    dbar (coordinatePrimitive r j a) z (coordinateDirection j) = a z := by
  let α : ℂ → ℂ := fun ζ => a (Function.update z j ζ)
  let G : Space n → ℂ := fun y => primitive r α (y j)
  have hT : DifferentiableAt ℝ (coordinatePrimitive r j a) z :=
    ((contDiffOn_coordinatePrimitive hrR j ha).differentiableOn (by simp)).differentiableAt
      ((isOpen_mixedPolydisk _ _ _ _).mem_nhds hz)
  have hα : DifferentiableAt ℝ (primitive r α) (z j) :=
    ((contDiffOn_frozenPrimitive hrR j ha hz).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (coordinate_mem_ball_of_mixed j hz))
  let L : Space n →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hG : DifferentiableAt ℝ G z :=
    hα.comp z (f := L) (L.differentiableAt.restrictScalars ℝ)
  have heq : dbar (coordinatePrimitive r j a) z (coordinateDirection j) =
      dbar G z (coordinateDirection j) := by
    apply dbar_eq_of_affine_line_eq hT hG
    intro t
    simp only [coordinatePrimitive, G, α, update_affine_line_same]
  rw [heq]
  have hc := dbar_comp_hasFDerivAt (g := L) (x := z) hα L.hasFDerivAt (coordinateDirection j)
  change dbar G z (coordinateDirection j) = dbar (primitive r α) (z j) (L (coordinateDirection j)) at hc
  rw [hc]
  have hL : L (coordinateDirection j) = 1 := coordinateDirection_apply j
  rw [hL]
  rw [CauchyGreenInverse.dbar_primitive (isOpen_lineDomain j r R z)
    (contDiffOn_lineInput j z ha)
    (fun _ hζ => update_mem_previous_mixedPolydisk hrR j hz hζ)
    (coordinate_mem_ball_of_mixed j hz)]
  simp [α]

private def retainedCoordinates {n : ℕ} (j : Fin n) : Space n →L[ℂ] Space n :=
  (updateCLM j).comp (ContinuousLinearMap.inl ℂ (Space n) ℂ)

private theorem retainedCoordinates_direction {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    retainedCoordinates j (coordinateDirection i) = coordinateDirection i := by
  ext q
  by_cases hq : q = j
  · subst q
    simp [retainedCoordinates, coordinateDirection, hij, Ne.symm hij]
  · simp [retainedCoordinates, Function.update_of_ne hq]

private theorem dbar_updated_input {n : ℕ} {r R : ℝ} (hrR : r < R)
    {i j : Fin n} (hij : i ≠ j)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R))
    {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) r) :
    dbar (fun y => a (Function.update y j ζ)) z (coordinateDirection i) =
      dbar a (Function.update z j ζ) (coordinateDirection i) := by
  have hm : Function.update z j ζ ∈ mixedPolydisk n j.val r R :=
    update_mem_previous_mixedPolydisk hrR j hz hζ
  have haD := (ha.differentiableOn (by simp)).differentiableAt
    ((isOpen_mixedPolydisk _ _ _ _).mem_nhds hm)
  have hup : HasFDerivAt (fun y : Space n => Function.update y j ζ)
      (retainedCoordinates j) z :=
    (updateCLM j).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z ζ)
  have hc := dbar_comp_hasFDerivAt (g := fun y : Space n => Function.update y j ζ)
    (x := z) haD hup (coordinateDirection i)
  simpa only [retainedCoordinates_direction hij] using hc

/-- Antiholomorphic differentiation in any other coordinate commutes with
the literal coordinate primitive. -/
theorem dbar_coordinatePrimitive_ne {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R))
    {i : Fin n} (hij : i ≠ j) {z : Space n}
    (hz : z ∈ mixedPolydisk n (j.val + 1) r R) :
    dbar (coordinatePrimitive r j a) z (coordinateDirection i) =
      coordinatePrimitive r j (fun y => dbar a y (coordinateDirection i)) z := by
  let H : Space n → ℂ := fun y => primitive r (fun ζ => a (Function.update y j ζ)) (z j)
  have hT : DifferentiableAt ℝ (coordinatePrimitive r j a) z :=
    ((contDiffOn_coordinatePrimitive hrR j ha).differentiableOn (by simp)).differentiableAt
      ((isOpen_mixedPolydisk _ _ _ _).mem_nhds hz)
  have hmap : ContDiffOn ℝ ∞ (fun y : Space n => (y, z j))
      (mixedPolydisk n (j.val + 1) r R) := contDiffOn_id.prodMk contDiffOn_const
  have hHsmooth : ContDiffOn ℝ ∞ H (mixedPolydisk n (j.val + 1) r R) :=
    (contDiffOn_jointPrimitive hrR j ha).comp (f := fun y : Space n => (y, z j)) hmap
      (fun y hy => ⟨hy, coordinate_mem_ball_of_mixed j hz⟩)
  have hH : DifferentiableAt ℝ H z :=
    (hHsmooth.differentiableOn (by simp)).differentiableAt
      ((isOpen_mixedPolydisk _ _ _ _).mem_nhds hz)
  have heq : dbar (coordinatePrimitive r j a) z (coordinateDirection i) =
      dbar H z (coordinateDirection i) := by
    apply dbar_eq_of_affine_line_eq hT hH
    intro t
    simp [coordinatePrimitive, H, coordinateDirection, Ne.symm hij]
  rw [heq]
  have hp := dbar_primitive_parameter (V := Space n)
    (U := mixedPolydisk n (j.val + 1) r R) (W := jointDomain j r R)
    (R := r) (F := fun p : Space n × ℂ => a (Function.update p.1 j p.2))
    (isOpen_mixedPolydisk _ _ _ _) (isOpen_jointDomain j r R)
    (contDiffOn_jointInput j ha) (jointDomain_subset hrR j) hz
    (coordinate_mem_ball_of_mixed j hz) (coordinateDirection i)
  change dbar H z (coordinateDirection i) = _ at hp
  rw [hp]
  apply primitive_congr (fun ζ hζ => dbar_updated_input hrR hij ha hz hζ)
    (ball_subset_closedBall (coordinate_mem_ball_of_mixed j hz))

/-- A previously vanishing antiholomorphic coordinate derivative remains
zero after applying a primitive in a different coordinate. -/
theorem dbar_coordinatePrimitive_eq_zero {n : ℕ} {r R : ℝ} (hrR : r < R) (j : Fin n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ ∞ a (mixedPolydisk n j.val r R))
    {i : Fin n} (hij : i ≠ j)
    (hvanish : ∀ y ∈ mixedPolydisk n j.val r R, dbar a y (coordinateDirection i) = 0)
    {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R) :
    dbar (coordinatePrimitive r j a) z (coordinateDirection i) = 0 := by
  rw [dbar_coordinatePrimitive_ne hrR j ha hij hz]
  change primitive r (fun ζ => dbar a (Function.update z j ζ) (coordinateDirection i)) (z j) = 0
  have heq := primitive_congr
    (fun ζ hζ => hvanish _ (update_mem_previous_mixedPolydisk hrR j hz hζ))
    (ball_subset_closedBall (coordinate_mem_ball_of_mixed j hz))
  exact heq.trans (primitive_zero r (z j))

end
end SedenionicHopf.DolbeaultCoordinatePrimitive
