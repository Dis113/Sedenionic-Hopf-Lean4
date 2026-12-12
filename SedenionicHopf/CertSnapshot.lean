import Mathlib.Tactic.Eval

/-!
# Literal snapshots of coefficient lists

Open this scope when using `eval%` to propose an intermediate list.
Every signed coefficient is represented by one integer constructor and
one natural-number literal. Each claimed equality with the source list
must be proved independently in the kernel.
-/

namespace SedenionicHopf.CertSnapshot

open Lean

private def render : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

@[scoped instance] def literalList : ToExpr (List Int) where
  toTypeExpr := mkApp (mkConst ``List [0]) (mkConst ``Int)
  toExpr xs :=
    let cons := mkApp (mkConst ``List.cons [0]) (mkConst ``Int)
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Int)
    xs.foldr (fun x tail => mkApp2 cons (render x) tail) nil

end SedenionicHopf.CertSnapshot
