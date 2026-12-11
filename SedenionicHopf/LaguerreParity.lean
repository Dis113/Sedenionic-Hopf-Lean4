import SedenionicHopf.LaguerreBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Parity

/-!
# Binomial inversion and Laguerre parity in Lemma 20.21

The finite transform below is triangular because binomial coefficients
above the diagonal vanish. Specializing the free variable to −1 gives
inversion, and specializing to −2 gives the doubling identity for the
Fourier transform of the Gaussian times a Laguerre polynomial.
-/

namespace SedenionicHopf.LaguerreParity

open Finset

variable {K : Type*}

section Ring
variable [CommRing K]

private theorem kernel (z : K) {i m : ℕ} (hi : i ≤ m) :
    (∑ b ∈ range (m+1), z^b * (m.choose b : K) * (b.choose i : K)) =
      z^i * (m.choose i : K) * (z+1)^(m-i) := by
  have he : m+1 = i + (m-i+1) := by omega
  rw [he, sum_range_add, sum_eq_zero, zero_add, add_pow, mul_sum]
  · refine sum_congr rfl fun k hk => ?_
    have hk' : i+k ≤ m := by rw [mem_range] at hk; omega
    rw [mul_assoc, ← Nat.cast_mul, Nat.choose_mul hk' (by omega), Nat.add_sub_cancel_left,
      Nat.cast_mul, pow_add, one_pow]
    ring
  · intro b hb
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hb), Nat.cast_zero, mul_zero]

private theorem extend {b n : ℕ} (hb : b < n) (F : ℕ → K) :
    (∑ k ∈ range (b+1), (b.choose k : K) * F k) = ∑ k ∈ range n, (b.choose k : K) * F k := by
  apply sum_subset (range_mono hb)
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (show b < k by rw [mem_range] at hk; omega),
    Nat.cast_zero, zero_mul]

/-- Weighted composition of two finite binomial transforms. -/
theorem binomial (m : ℕ) (z : K) (F : ℕ → K) :
    (∑ b ∈ range (m+1), z^b * (m.choose b : K) *
      ∑ k ∈ range (b+1), (b.choose k : K) * F k) =
    ∑ k ∈ range (m+1), z^k * (m.choose k : K) * (z+1)^(m-k) * F k := by
  calc
    _ = ∑ b ∈ range (m+1), ∑ k ∈ range (m+1),
        z^b * (m.choose b : K) * (b.choose k : K) * F k := by
      refine sum_congr rfl fun b hb => ?_
      rw [extend (mem_range.mp hb) F, mul_sum]
      exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_mul, kernel z (Nat.le_of_lt_succ (mem_range.mp hk))]

/-- Alternating binomial inversion in a commutative ring. -/
theorem inversion (m : ℕ) (F : ℕ → K) :
    (∑ b ∈ range (m+1), (-1:K)^b * (m.choose b : K) *
      ∑ k ∈ range (b+1), (b.choose k : K) * F k) = (-1:K)^m * F m := by
  rw [binomial, neg_add_cancel, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
  · simp
  · intro k hk hkm
    have h : m-k ≠ 0 := by rw [mem_range] at hk; omega
    rw [zero_pow h, mul_zero, zero_mul]

end Ring

section Field
variable [Field K]

private def terms (t : K) (k : ℕ) : K :=
  (-1:K)^k * t^k / (k.factorial : K)

private theorem L_eq (b : ℕ) (t : K) :
    L b t = ∑ k ∈ range (b+1), (b.choose k : K) * terms t k := by
  unfold L terms
  exact sum_congr rfl fun k _ => by ring

@[simp] theorem L_zero (b : ℕ) : L b (0:K) = 1 := by
  rw [L, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos b))]
  · simp
  · intro k _ hk
    rw [zero_pow hk, mul_zero, zero_div]

/-- The finite identity implementing the Fourier eigenvalue under doubling. -/
theorem doubling (b : ℕ) (x : K) :
    (∑ k ∈ range (b+1), (-2:K)^k * (b.choose k : K) * L k x) =
      (-1:K)^b * L b (2*x) := by
  simp_rw [L_eq]
  rw [binomial, mul_sum, show (-2:K)+1 = -1 by ring]
  refine sum_congr rfl fun k hk => ?_
  have hkb : k ≤ b := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold terms
  rw [neg_pow (2:K), mul_pow,
    show (-1:K)^b = (-1:K)^k * (-1:K)^(b-k) by rw [← pow_add,Nat.add_sub_of_le hkb]]
  ring


variable [CharZero K]

/-- Monomial expansion from the second displayed inversion formula. -/
theorem monomial (m : ℕ) (t : K) :
    t^m = (m.factorial : K) * ∑ b ∈ range (m+1), (-1:K)^b * (m.choose b : K) * L b t := by
  simp_rw [L_eq]
  rw [inversion, terms, ← mul_div_assoc, ← mul_assoc ((-1:K)^m),
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).symm

/-- Synthesis in the ordinary Laguerre basis for a finite coefficient sequence. -/
theorem synthesis (n : ℕ) (P : ℕ → K) (t : K) :
    eval n P t = ∑ b ∈ range n, coeff n P b * L b t := by
  calc
    _ = ∑ m ∈ range n, ∑ b ∈ range n,
        P m * ((m.factorial : K) * ((-1:K)^b * (m.choose b : K) * L b t)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [monomial, mul_sum, mul_sum]
      refine sum_subset (range_mono (mem_range.mp hm)) ?_
      intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (show m < b by rw [mem_range] at hb; omega),
        Nat.cast_zero, mul_zero, zero_mul, mul_zero, mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [coeff, mul_sum, sum_mul]
      exact sum_congr rfl fun m _ => by ring

end Field

section Parity
variable [CommRing K] {n : ℕ} {S T : ℕ → K}

theorem coeff_add (n : ℕ) (S T : ℕ → K) (b : ℕ) :
    coeff n (S + T) b = coeff n S b + coeff n T b := by
  simp only [coeff, Pi.add_apply, mul_add, sum_add_distrib]

theorem coeff_sub (n : ℕ) (S T : ℕ → K) (b : ℕ) :
    coeff n (S - T) b = coeff n S b - coeff n T b := by
  simp only [coeff, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem coeff_zero {b : ℕ} (P : ℕ → K) (hb : n ≤ b) : coeff n P b = 0 := by
  rw [coeff, sum_eq_zero, mul_zero]
  intro m hm
  rw [Nat.choose_eq_zero_of_lt ((mem_range.mp hm).trans_le hb), Nat.cast_zero, mul_zero, zero_mul]

/-- For the coefficient sequences S and T of the products RS and RT,
the unwanted Laguerre indices vanish. Thus replacing S+T by S−T
multiplies each Laguerre coefficient by its Fourier sign. -/
theorem parity (hs : ∀ b < n, Odd b → coeff n S b = 0)
    (ht : ∀ b < n, Even b → coeff n T b = 0) (b : ℕ) :
    coeff n (S - T) b = (-1:K)^b * coeff n (S + T) b := by
  by_cases hb : b < n
  · rw [coeff_add, coeff_sub]
    rcases Nat.even_or_odd b with he | ho
    · rw [he.neg_one_pow, ht b hb he, add_zero, sub_zero, one_mul]
    · rw [ho.neg_one_pow, hs b hb ho, zero_add, zero_sub, neg_one_mul]
  · rw [coeff_zero _ (le_of_not_gt hb), coeff_zero _ (le_of_not_gt hb), mul_zero]

end Parity

/-- The signed Laguerre series of P = RS + RT evaluates to Q = RS − RT. -/
theorem signed_synthesis [Field K] [CharZero K] {n : ℕ} {S T : ℕ → K}
    (hs : ∀ b < n, Odd b → coeff n S b = 0)
    (ht : ∀ b < n, Even b → coeff n T b = 0) (t : K) :
    eval n (S - T) t = ∑ b ∈ range n, (-1:K)^b * coeff n (S + T) b * L b t := by
  rw [synthesis]
  exact sum_congr rfl fun b _ => by rw [parity hs ht]

end SedenionicHopf.LaguerreParity
