import SedenionicHopf.EuclideanWirtinger

/-!
# Explicit generators for the E₈ example of Proposition 20.6

The first generator is the all-halves vector. The other seven generate
the even-sum integer lattice on the last seven real coordinates. Pairing
the first four with the last four gives the complex coordinates.
-/

namespace SedenionicHopf.PolarizedE8Data

open EuclideanWirtinger

noncomputable section

/-- Twice the coordinate matrix, with generators as columns. -/
def mat (i j : Fin 8) : ℤ :=
  if j = 0 then 1 else if i = 7 then (if j = 7 then 4 else -2) else if i = j then 2 else 0

def vec (j : Fin 8) : Source 4 :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun k : Fin 4 =>
    ((mat (k.castAdd 4) j : ℂ) + (mat (k.natAdd 4) j : ℂ) * Complex.I) / 2)

end

end SedenionicHopf.PolarizedE8Data
