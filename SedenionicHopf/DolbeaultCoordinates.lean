import SedenionicHopf.DolbeaultMaps
import SedenionicHopf.CauchyPolydiskAnalytic
import Mathlib.LinearAlgebra.StdBasis

/-! # Actual coordinate domains for the finite Dolbeault construction -/

namespace SedenionicHopf.DolbeaultCoordinates

open Complex Set Metric
open scoped ContDiff Topology
open CauchyPolydisk DolbeaultDerivative

noncomputable section

/-- The standard complex coordinate direction. -/
def coordinateDirection {n : ℕ} (j : Fin n) : Space n := Pi.single j 1

@[simp] theorem coordinateDirection_apply {n : ℕ} (j : Fin n) :
    coordinateDirection j j = 1 := by simp [coordinateDirection]

@[simp] theorem coordinateDirection_apply_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    coordinateDirection j i = 0 := by simp [coordinateDirection, h]

theorem coordinateDirection_eq_basis {n : ℕ} (j : Fin n) :
    coordinateDirection j = Pi.basisFun ℂ (Fin n) j := by
  simp [coordinateDirection, Pi.basisFun_apply]

/-- Replacing one coordinate is a continuous complex linear map of the
original vector and the replacement coordinate jointly. -/
def updateCLM {n : ℕ} (j : Fin n) : (Space n × ℂ) →L[ℂ] Space n where
  toFun p := Function.update p.1 j p.2
  map_add' := by
    intro p q
    ext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  map_smul' := by
    intro c p
    ext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [Function.update_of_ne hi]
  cont := continuous_update j

@[simp] theorem updateCLM_apply {n : ℕ} (j : Fin n) (z : Space n) (a : ℂ) :
    updateCLM j (z, a) = Function.update z j a := rfl

/-- Replacement along its own coordinate removes the old line parameter. -/
theorem update_affine_line_same {n : ℕ} (j : Fin n) (z : Space n) (t a : ℂ) :
    Function.update (z + t • coordinateDirection j) j a = Function.update z j a := by
  ext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [Function.update_of_ne hi, coordinateDirection, hi]

/-- Replacement in a different coordinate commutes with the affine line. -/
theorem update_affine_line_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : Space n) (t a : ℂ) :
    Function.update (z + t • coordinateDirection i) j a =
      Function.update z j a + t • coordinateDirection i := by
  ext q
  by_cases hq : q = j
  · subst q
    simp [coordinateDirection, hij, Ne.symm hij]
  · simp [Function.update_of_ne hq]

/-- First `k` coordinates have radius `r`; the remaining ones retain the
larger radius `R` needed by subsequent coordinate integrals. -/
def mixedPolydisk (n k : ℕ) (r R : ℝ) : Set (Space n) :=
  {z | ∀ j, ‖z j‖ < if j.val < k then r else R}

theorem isOpen_mixedPolydisk (n k : ℕ) (r R : ℝ) :
    IsOpen (mixedPolydisk n k r R) := by
  have heq : mixedPolydisk n k r R =
      ⋂ j : Fin n, {z : Space n | ‖z j‖ < if j.val < k then r else R} := by
    ext z
    simp [mixedPolydisk]
  rw [heq]
  exact isOpen_iInter_of_finite
    (fun j => isOpen_lt (continuous_apply j).norm continuous_const)

@[simp] theorem mixedPolydisk_zero (n : ℕ) (r R : ℝ) :
    mixedPolydisk n 0 r R = polydisk n R := by
  ext z
  simp [mixedPolydisk, polydisk]

@[simp] theorem mixedPolydisk_self (n : ℕ) (r R : ℝ) :
    mixedPolydisk n n r R = polydisk n r := by
  ext z
  simp [mixedPolydisk, polydisk, Fin.is_lt]

/-- Each induction step shrinks exactly one coordinate. -/
theorem mixedPolydisk_succ_subset {n k : ℕ} {r R : ℝ} (hrR : r ≤ R) :
    mixedPolydisk n (k + 1) r R ⊆ mixedPolydisk n k r R := by
  intro z hz j
  have hj := hz j
  by_cases hk : j.val < k
  · have hk' : j.val < k + 1 := by omega
    simpa only [if_pos hk, if_pos hk'] using hj
  · by_cases hk' : j.val < k + 1
    · simp only [if_pos hk'] at hj
      simpa only [if_neg hk] using hj.trans_le hrR
    · simpa only [if_neg hk, if_neg hk'] using hj

/-- Any smaller closed polydisk is contained in every mixed domain. -/
theorem closedPolydisk_subset_mixed {n k : ℕ} {s r R : ℝ}
    (hsr : s < r) (hsR : s < R) :
    closedPolydisk n s ⊆ mixedPolydisk n k r R := by
  intro z hz j
  split_ifs
  · exact (hz j).trans_lt hsr
  · exact (hz j).trans_lt hsR

/-- Replacing one coordinate preserves the mixed domain when the
replacement satisfies that coordinate's actual radius bound. -/
theorem update_mem_mixedPolydisk {n k : ℕ} {r R : ℝ} {z : Space n}
    (hz : z ∈ mixedPolydisk n k r R) (j : Fin n) {a : ℂ}
    (ha : ‖a‖ < if j.val < k then r else R) :
    Function.update z j a ∈ mixedPolydisk n k r R := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa using ha
  · simpa only [Function.update_of_ne hi] using hz i

/-- The circle of the newly processed coordinate still lies strictly
inside the larger old domain, including its whole enclosed closed disk. -/
theorem update_mem_previous_mixedPolydisk {n : ℕ} {r R : ℝ} (hrR : r < R)
    (j : Fin n) {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R)
    {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) r) :
    Function.update z j a ∈ mixedPolydisk n j.val r R := by
  apply update_mem_mixedPolydisk (mixedPolydisk_succ_subset hrR.le hz) j
  simp only [lt_self_iff_false, if_false]
  have ha' : ‖a‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using ha
  exact ha'.trans_lt hrR

/-- The evaluation coordinate is genuinely inside the integration circle. -/
theorem coordinate_mem_ball_of_mixed {n : ℕ} {r R : ℝ} (j : Fin n)
    {z : Space n} (hz : z ∈ mixedPolydisk n (j.val + 1) r R) :
    z j ∈ ball (0 : ℂ) r := by
  simpa only [mem_ball, dist_zero_right, Nat.lt_succ_self, if_true] using hz j

end
end SedenionicHopf.DolbeaultCoordinates
