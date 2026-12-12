import SedenionicHopf.CertFactors
import SedenionicHopf.RationalNodes

/-!
# Multiplication by the simple and double interpolation factors

Use the same nodes as the polynomial in RationalNodes. The factor at
one occurs once, and each of the 41 remaining factors occurs twice.
-/

namespace SedenionicHopf.CertNodes

open Polynomial CertPoly

export CertFactors (a b nodes twice applyNodes product)

theorem cast_a : (a : ℝ) = RationalNodes.A := by norm_num [a,RationalNodes.A]
theorem cast_b : (b : ℝ) = RationalNodes.B := by norm_num [b,RationalNodes.B]

theorem nodes_nodup : nodes.Nodup := by decide +kernel

theorem nodes_eq : nodes.toFinset = RationalNodes.doubleNodes := by decide +kernel

theorem poly_linear (l : List ℤ) :
    poly (lin a (-b) l) = RationalNodes.linear * poly l := by
  rw [poly_lin,Int.cast_neg,map_neg,neg_mul,← sub_eq_add_neg,cast_a,cast_b]
  rfl

private theorem poly_fold (qs : List ℕ) (l : List ℤ) :
    poly (qs.foldr twice l) =
      (qs.map (fun q : ℕ => (C (RationalNodes.A * q) - C RationalNodes.B * X)^2)).prod * poly l := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons,twice,poly_lin,poly_lin,ih,List.map_cons,List.prod_cons]
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_neg,map_neg,neg_mul,← sub_eq_add_neg,cast_a,cast_b]
    simp only [sq,mul_assoc]

private theorem length_fold (qs : List ℕ) (l : List ℤ) :
    (qs.foldr twice l).length = l.length + 2 * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons,twice,length_lin,length_lin,ih,List.length_cons]
    omega

theorem poly_product (l : List ℤ) : poly (product l) = RationalNodes.R * poly l := by
  rw [product,applyNodes,poly_linear,poly_fold,RationalNodes.R,RationalNodes.D,← nodes_eq,
    List.prod_toFinset _ nodes_nodup,mul_assoc]

theorem length_product (l : List ℤ) : (product l).length = l.length + 83 := by
  rw [product,applyNodes,length_lin,length_fold]
  rfl

end SedenionicHopf.CertNodes
