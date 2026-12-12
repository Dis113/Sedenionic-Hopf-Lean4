import SedenionicHopf.CertPoly
import SedenionicHopf.LaguerreBasis

/-!
# Kernel computation of the parity constraints in Lemma 20.21

Evaluate m! (m choose b) by exact division and take a dot product
against the integer coefficients in ascending order. The sign (-1)^b
can be omitted when testing for zero.
-/

namespace SedenionicHopf.CertParity

open Finset

private def weight (b m : ℕ) : ℕ :=
  m.factorial * (m.factorial / (b.factorial * (m-b).factorial))

private def dot (b : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | z::zs, m =>
    if m < b then dot b zs (m+1)
    else (weight b m : ℤ) * z + dot b zs (m+1)

/-- Check a block of coefficients b = 2(start+j)+r, starting at j=0. -/
def check (l : List ℤ) (r start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check l r start n && (dot (2*(start+n) + r) l 0 == 0)

private theorem dot_sum (b : ℕ) (l : List ℤ) (m n : ℕ) (hl : l.length ≤ n) :
    dot b l m =
      ∑ i ∈ range n, ((m+i).factorial:ℤ) * ((m+i).choose b:ℤ) * l.getD i 0 := by
  induction l generalizing m n with
  | nil => simp [dot]
  | cons z zs ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have hs : zs.length ≤ n := by simpa using hl
      rw [dot, sum_range_succ']
      have step (i : ℕ) : m + (i+1) = m+1+i := by omega
      conv_rhs =>
        lhs
        arg 2
        ext i
        rw [step,List.getD_cons_succ]
      simp only [List.getD_cons_zero,Nat.add_zero]
      rw [ih _ _ hs, add_comm (∑ _ ∈ _, _)]
      split
      · rename_i h
        simp [Nat.choose_eq_zero_of_lt h]
      · rename_i h
        rw [weight,Nat.choose_eq_factorial_div_factorial (le_of_not_gt h), Nat.cast_mul]

private theorem check_iff (l : List ℤ) (r s n : ℕ) :
    check l r s n = true ↔ ∀ j < n, dot (2*(s+j) + r) l 0 = 0 := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    rw [check,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨h,h'⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact h j hj'
      · exact h'
    · exact fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h n (Nat.lt_succ_self n)⟩

/-- Concatenate adjacent checks without reducing their large integers again. -/
theorem join {l : List ℤ} {r s m n : ℕ} (h1 : check l r s m = true)
    (h2 : check l r (s+m) n = true) : check l r s (m+n) = true := by
  rw [check_iff] at h1 h2 ⊢
  intro j hj
  by_cases hm : j < m
  · exact h1 j hm
  · rw [show s+j = s+m+(j-m) by omega]
    exact h2 (j-m) (by omega)

open CertPoly

private theorem vanish {l : List ℤ} {b : ℕ} (hl : l.length ≤ 168) (h : dot b l 0 = 0) :
    LaguerreParity.coeff 168 (poly l).coeff b = 0 := by
  rw [dot_sum b l 0 168 hl] at h
  simp only [Nat.zero_add] at h
  rw [LaguerreParity.coeff]
  apply mul_eq_zero_of_right
  simp_rw [coeff_poly]
  exact_mod_cast h

/-- Eliminate all 84 odd Laguerre indices of RS. -/
theorem odd {l : List ℤ} (hl : l.length ≤ 168) (hc : check l 1 0 84 = true) :
    ∀ b < 168, Odd b → LaguerreParity.coeff 168 (poly l).coeff b = 0 := by
  rw [check_iff] at hc
  rintro _ hb ⟨j,rfl⟩
  exact vanish hl (by simpa using hc j (by omega))

/-- Eliminate all 84 even Laguerre indices of RT. -/
theorem even {l : List ℤ} (hl : l.length ≤ 168) (hc : check l 0 0 84 = true) :
    ∀ b < 168, Even b → LaguerreParity.coeff 168 (poly l).coeff b = 0 := by
  rw [check_iff] at hc
  rintro _ hb ⟨j,rfl⟩
  exact vanish hl (by simpa [two_mul] using hc j (by omega))

end SedenionicHopf.CertParity
