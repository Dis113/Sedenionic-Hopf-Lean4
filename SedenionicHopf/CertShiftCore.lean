import SedenionicHopf.CertFactors

/-!
# Integer Horner shift and division by the simple node factor

The constant term comes first in all coefficient lists. The shift can
be computed by blocks, with each block taking the previous suffix as
its initial state.
-/

namespace SedenionicHopf.CertShiftCore

open CertPoly CertFactors

/-- Horner expansion of the polynomial at A/B + X, multiplied by
B to the power length minus one for a nonempty list. -/
def shift : List ℤ → List ℤ
  | [] => []
  | c :: l => CertPoly.add [b ^ l.length * c] (lin a b (shift l))

theorem length_shift (l : List ℤ) : (shift l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [shift,length_add,length_lin,List.length_cons,List.length_nil,ih]
    omega

def allPositive (l : List ℤ) : Bool := l.all fun c => decide (0 < c)

private def divide (u : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l =>
    let v := (c + b * u) / a
    v :: divide v l

/-- Compute candidate coefficients of the quotient by A − BX.
The last coefficient of the dividend is checked by the product identity. -/
def quotient (l : List ℤ) : List ℤ := divide 0 l.dropLast

private theorem length_divide (u : ℤ) (l : List ℤ) : (divide u l).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons c l ih => simp only [divide,List.length_cons,ih]

theorem length_quotient (l : List ℤ) : (quotient l).length = l.length - 1 := by
  rw [quotient,length_divide,List.length_dropLast]

def resume (u : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => u
  | _ + 1, [] => u
  | j + 1, c :: l => CertPoly.add [b ^ l.length * c] (lin a b (resume u j l))

/-- Process j coefficients starting at i, given the shifted tail at i+j. -/
def block (l : List ℤ) (i j : ℕ) (u : List ℤ) : List ℤ :=
  resume u j (l.drop i)

end SedenionicHopf.CertShiftCore
