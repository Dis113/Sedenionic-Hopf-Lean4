import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Field.Basic

/-!
# Finite coefficient conventions for the Laguerre test in Lemma 20.21

The parameter n is the number of monomial coefficients, including the
constant term. The degree-167 test uses n = 168.
-/

namespace SedenionicHopf.LaguerreParity

open Finset

variable {K : Type*}

/-- The ordinary Laguerre polynomial, normalized by L_b(0) = 1. -/
def L [Field K] (b : ℕ) (t : K) : K :=
  ∑ k ∈ range (b+1), (-1:K)^k * (b.choose k : K) * t^k / (k.factorial : K)

/-- Evaluate the first n monomial coefficients. -/
def eval [CommRing K] (n : ℕ) (P : ℕ → K) (t : K) : K :=
  ∑ m ∈ range n, P m * t^m

/-- The Laguerre coefficient formula uses only ring operations and is
therefore also available for exact integer checks. -/
def coeff [CommRing K] (n : ℕ) (P : ℕ → K) (b : ℕ) : K :=
  (-1:K)^b * ∑ m ∈ range n, (m.factorial : K) * (m.choose b : K) * P m

end SedenionicHopf.LaguerreParity
