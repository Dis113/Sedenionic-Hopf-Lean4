import Lean

/-!
# Literal input for the two interpolation vectors

Decimal strings are split into small blocks for linear parsing followed
by balanced multiplication. The elaborator emits only integer literals.
All properties of these integers are proved in separate declarations.
-/

namespace SedenionicHopf.CertInput

open Lean

private def block (s : String) (lo n : Nat) : Nat :=
  if n ≤ 80 then Id.run do
    let mut v := 0
    for i in [lo:lo+n] do
      v := v * 10 + (s.get ⟨i⟩).toNat - 48
    return v
  else
    let m := n / 2
    block s lo (n-m) * 10^m + block s (lo+n-m) m
termination_by n
decreasing_by all_goals omega

elab "certInt% " x:str : term => do
  let s := x.getString
  let neg := s.startsWith "-"
  let lo := if neg then 1 else 0
  let n := s.utf8ByteSize - lo
  if n == 0 || !((s.drop lo).all Char.isDigit) then
    throwErrorAt x "expected a signed decimal integer"
  let k := block s lo n
  if neg && k > 0 then return mkApp (mkConst ``Int.negSucc) (mkRawNatLit (k-1))
  return mkApp (mkConst ``Int.ofNat) (mkRawNatLit k)

end SedenionicHopf.CertInput
