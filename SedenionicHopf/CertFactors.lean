import SedenionicHopf.CertPoly

/-!
# Integer operations for the interpolation factors

Apply the 41 double factors from right to left, followed by the
simple factor. Sublist products can be checked in separate blocks.
-/

namespace SedenionicHopf.CertFactors

open CertPoly

def a : ℤ := 299915880331474819921778233
def b : ℤ := 41338072755651595008451120

def nodes : List ℕ :=
  [3,4,7,9,12,13,16,19,21,25,27,28,31,36,37,39,43,48,49,52,57,61,
    63,64,67,73,75,76,79,81,84,91,93,97,100,103,108,109,111,112,117]

def twice (q : ℕ) (l : List ℤ) :=
  lin (a * q) (-b) (lin (a * q) (-b) l)

def applyNodes (qs : List ℕ) (l : List ℤ) : List ℤ := qs.foldr twice l

def product (l : List ℤ) := lin a (-b) (applyNodes nodes l)

end SedenionicHopf.CertFactors
