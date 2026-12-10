import SedenionicHopf.EuclideanWirtinger

/-!
# Real coordinates of the 24-dimensional lattice in Proposition 20.6

A systematic binary Golay generator uses the identity block and the
symmetric block A below. The lattice generators are the shifted all-ones
vector, eleven doubled codewords, eleven differences of multiples of four,
and the last coordinate times eight. Reflecting real coordinate 12 before
pairing the two halves makes the imaginary Gram matrix integral.
-/

namespace SedenionicHopf.PolarizedLeechData

open EuclideanWirtinger

def A (i j : Fin 12) : ℤ :=
  if i = 0 ∨ j = 0 then (if i = j then 0 else 1)
  else if (i.val + j.val - 2) % 11 ∈ ([1, 3, 4, 5, 9] : List ℕ) then 0 else 1

def raw (i j : Fin 24) : ℤ :=
  if j = 0 then (if i = 23 then -3 else 1)
  else if j.val < 12 then
    if i.val < 12 then (if i = j then 2 else 0)
    else 2 * A ⟨i.val - 12, by omega⟩ ⟨j.val % 12, by omega⟩
  else if i = 23 then (if j = 23 then 8 else -4)
  else if i = j then 4 else 0

def mat (i j : Fin 24) : ℤ := if i = 12 then -raw i j else raw i j

def coord (r : Fin 24 → ℤ) (i : Fin 24) := ∑ j, mat i j * r j

noncomputable def vec (j : Fin 24) : Source 12 :=
  (WithLp.equiv 2 (Fin 12 → ℂ)).symm (fun k : Fin 12 =>
    ((mat (k.castAdd 12) j : ℂ) + (mat (k.natAdd 12) j : ℂ) * Complex.I) / (↑(Real.sqrt 8) : ℂ))

end SedenionicHopf.PolarizedLeechData
