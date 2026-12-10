import SedenionicHopf.PolarizedE8
import SedenionicHopf.E8ShellCount

/-!
# The 240 shortest vectors for the E₈ basis

Twice the eight real coordinates have equal parity and sum divisible
by four. These two conditions suffice to recover the integer coefficients
in the chosen basis. The squared norm equation then reduces to the finite
count in `E8ShellCount`.
-/

namespace SedenionicHopf.E8Shell

open PolarizedMultiplier PolarizedE8Data PolarizedE8Basis

noncomputable section

private def coords (r : Fin 8 → ℤ) (i : Fin 8) : ℤ := ∑ j, mat i j * r j

private def recover (v : Fin 8 → ℤ) (i : Fin 8) : ℤ :=
  if i = 0 then v 0 else if i = 7 then (∑ j, v j) / 4 - 2 * v 0 else (v i - v 0) / 2

private theorem first (r : Fin 8 → ℤ) : coords r 0 = r 0 := by
  simp +decide [coords, Fin.sum_univ_eight, mat]

private theorem middle (r : Fin 8 → ℤ) (i : Fin 8) (hi : i ≠ 0) (hi' : i ≠ 7) :
    coords r i = r 0 + 2 * r i := by
  fin_cases i <;> simp +decide [coords, Fin.sum_univ_eight, mat] at *

private theorem total (r : Fin 8 → ℤ) : (∑ i, coords r i) = 8 * r 0 + 4 * r 7 := by
  simp +decide [coords, Fin.sum_univ_eight, mat]
  ring

private theorem parity (r : Fin 8 → ℤ) (i : Fin 8) : coords r i % 2 = coords r 0 % 2 := by
  rw [first]
  by_cases hi : i = 0
  · rw [hi, first]
  by_cases hi' : i = 7
  · simp +decide [hi', coords, Fin.sum_univ_eight, mat]
    omega
  rw [middle r i hi hi']
  omega

private theorem recover_coords (r : Fin 8 → ℤ) : recover (coords r) = r := by
  funext i
  rw [recover, first, total]
  split_ifs with h h'
  · rw [h]
  · rw [h']; omega
  · rw [middle _ _ h h']; omega

private theorem coords_recover {v : Fin 8 → ℤ} (hv : v ∈ E8ShellCount.vectors) :
    coords (recover v) = v := by
  obtain ⟨-,hs,hp⟩ := (E8ShellCount.mem_vectors v).mp hv
  have h0 : recover v 0 = v 0 := by simp [recover]
  have h (i : Fin 8) (hi : i ≠ 7) : coords (recover v) i = v i := by
    by_cases hi' : i = 0
    · rw [hi', first, h0]
    rw [middle _ _ hi' hi, h0, recover, if_neg hi', if_neg hi]
    have := hp i
    omega
  funext i
  by_cases hi : i = 7
  · have ht : ∑ j, coords (recover v) j = ∑ j, v j := by
      rw [total, h0, recover, if_neg (by decide : (7 : Fin 8) ≠ 0), if_pos rfl]
      omega
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, h 0 (by decide), h 1 (by decide),
      h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)] at ht
    rw [hi]
    exact add_left_cancel ht
  exact h i hi

private theorem component (r : Fin 8 → ℤ) (k : Fin 4) :
    point basis r k = ((coords r (k.castAdd 4) : ℂ) +
      (coords r (k.natAdd 4) : ℂ) * Complex.I) / 2 := by
  rw [coe_basis, point]
  change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin 4 => ℂ) k) (∑ i, (r i : ℂ) • vec i) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coords, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (r i : ℂ) * (((mat (k.castAdd 4) i : ℂ) +
    (mat (k.natAdd 4) i : ℂ) * Complex.I) / 2) = _
  ring

private theorem norm_iff (r : Fin 8 → ℤ) :
    ‖point basis r‖ ^ 2 = 2 ↔ (∑ i, coords r i ^ 2) = 8 := by
  have he : 4 * ‖point basis r‖ ^ 2 = ((∑ i, coords r i ^ 2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Finset.mul_sum,
      Fin.sum_univ_add (a := 4) (b := 4) (fun i => coords r i ^ 2),
      Int.cast_add, Int.cast_sum, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [component, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h : ‖point basis r‖ ^ 2 = 2 ↔ ((∑ i, coords r i ^ 2 : ℤ) : ℝ) = 8 := by
    constructor <;> intro <;> linarith
  exact h.trans (by norm_cast)

/-- The shortest vectors in the integer coordinates of the polarized E₈ basis. -/
def shell : Finset (Fin 8 → ℤ) := E8ShellCount.vectors.image recover

theorem mem_shell (r : Fin 8 → ℤ) : r ∈ shell ↔ ‖point basis r‖ ^ 2 = 2 := by
  rw [shell, Finset.mem_image, norm_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [coords_recover hv]
    exact ((E8ShellCount.mem_vectors _).mp hv).1
  · intro h
    refine ⟨coords r,(E8ShellCount.mem_vectors _).mpr ⟨h,?_,parity r⟩,recover_coords r⟩
    rw [total]
    omega

theorem card_shell : shell.card = 240 := by
  rw [shell, Finset.card_image_of_injOn, E8ShellCount.card_vectors]
  intro u hu v hv h
  rw [← coords_recover hu, h, coords_recover hv]

end
end SedenionicHopf.E8Shell
