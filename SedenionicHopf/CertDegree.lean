import SedenionicHopf.RationalNodes
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Exact degrees of the two polynomials in Lemma 20.21

The 41 double nodes and the simple node contribute 83 degrees.
Positivity of the top coefficients of the shifted G and unshifted H
ensures that both products have degree exactly 167.
-/

namespace SedenionicHopf.CertDegree

open Polynomial RationalNodes

private theorem factor (c : ℝ) : (C c - C B * X).natDegree = 1 := by
  have h : (C B * X).natDegree = 1 := natDegree_C_mul_X _ (by norm_num [B])
  exact (natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C,h]; decide)).trans h

private theorem mul {p q : ℝ[X]} {m n : ℕ}
    (hp : p.natDegree = m) (hq : q.natDegree = n) (hm : 0 < m) (hn : 0 < n) :
    (p * q).natDegree = m+n := by
  rw [natDegree_mul (ne_zero_of_natDegree_gt (hm.trans_eq hp.symm))
    (ne_zero_of_natDegree_gt (hn.trans_eq hq.symm)),hp,hq]

private theorem node_degree : R.natDegree = 83 := by
  have hD : D.natDegree = 82 := by
    rw [D,natDegree_prod]
    · simp only [natDegree_pow,factor,mul_one,Finset.sum_const,nsmul_eq_mul,nodes.1]
      rfl
    · intro i _
      exact pow_ne_zero 2 (ne_zero_of_natDegree_gt (zero_lt_one.trans_eq (factor _).symm))
  exact mul (factor A) hD (by decide) (by decide)

theorem degrees {S T H : ℝ[X]} (hc : RationalNodes.Conditions S T H) :
    (R * (S + T)).natDegree = 167 ∧ (R * (S - T)).natDegree = 167 := by
  obtain ⟨hdiv,_,_,_,_,hg,hh,_,hsg,hsh⟩ := hc
  have hG : (S+T).natDegree = 84 := by
    refine le_antisymm hg ?_
    have h := le_natDegree_of_ne_zero (hsg 84 le_rfl).ne'
    simpa only [natDegree_comp,add_comm (C (A/B)),natDegree_X_add_C,mul_one] using h
  have hH : H.natDegree = 83 :=
    le_antisymm hh (le_natDegree_of_ne_zero (hsh 83 le_rfl).ne')
  have hT : (S-T).natDegree = 84 := by
    rw [hdiv]
    exact mul (factor A) hH (by decide) (by decide)
  exact ⟨mul node_degree hG (by decide) (by decide), mul node_degree hT (by decide) (by decide)⟩

end SedenionicHopf.CertDegree
