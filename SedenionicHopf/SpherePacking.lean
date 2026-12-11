import SedenionicHopf.HopfPacking

/-!
# Packing a spherical band for Theorem 20.19

A separated family in a band of width K/R admits two independent stacks
of ⌈R⌉ layers. Radial expansion puts the centers between radii R and 2R,
so their coordinates along the band normal are bounded by 2K. Translations
along that normal with step 4K + 1 keep distinct stacks separated.
The ambient volume bound divided by both layer counts saves two powers of R.
-/

namespace SedenionicHopf.SpherePacking

open Finset EuclideanWirtinger HopfPacking
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {R K r : ℝ}

private theorem shift_sep {u v ξ : E} (hξ : ‖ξ‖ = 1)
    (hu : |⟪ξ, u⟫_ℝ| ≤ 2*K) (hv : |⟪ξ, v⟫_ℝ| ≤ 2*K)
    (hK : 0 ≤ K) {a b : ℕ} (hab : a < b) :
    1/2 ≤ ‖(u + ((4*K+1)*(a:ℝ)) • ξ) - (v + ((4*K+1)*(b:ℝ)) • ξ)‖ := by
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b from hab)
  have hs := mul_le_mul_of_nonneg_left hab' (by positivity : 0 ≤ 4*K+1)
  have h := real_inner_le_norm ξ
    ((v + ((4*K+1)*(b:ℝ)) • ξ) - (u + ((4*K+1)*(a:ℝ)) • ξ))
  rw [hξ, one_mul] at h
  rw [norm_sub_rev]
  refine le_trans ?_ h
  rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hξ]
  linarith only [hs, (abs_le.mp hu).2, (abs_le.mp hv).1]

private theorem radial_sep {θ : ι → E} (hR : 1 ≤ R) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {k l : ℕ} (hij : (i,k) ≠ (j,l)) :
    1/2 ≤ ‖(R+(k:ℝ)) • θ i - (R+(l:ℝ)) • θ j‖ := by
  have hR' := zero_lt_one.trans_le hR
  rcases lt_trichotomy k l with h|rfl|h
  · exact radial (hθ i hi) (hθ j hj) hR'.le h
  · have hne : i ≠ j := fun e => hij (by rw [e])
    rw [← smul_sub, norm_smul_of_nonneg (by positivity : 0 ≤ R+(k:ℝ))]
    calc
      (1:ℝ)/2 = (R/2)*(1/R) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (hsep i hi j hj hne)
        (by positivity) (by positivity)
  · rw [norm_sub_rev]
    exact radial (hθ j hj) (hθ i hi) hR'.le h

/-- For a fixed unit normal, a band of half-width K/R contains at most
a constant times R^(2n-2) points of any 1/R-separated family. -/
theorem band_count_inv {n : ℕ} (hn : 2 ≤ n) (hK : 0 ≤ K)
    {θ : ι → Source n} {ξ : Source n} (hR : 1 ≤ R)
    (hξ : ‖ξ‖ = 1) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/R ≤ ‖θ i - θ j‖)
    (hband : ∀ i ∈ s, |⟪ξ, θ i⟫_ℝ| ≤ K/R) :
    (s.card : ℝ) ≤ 12^(2*n) * (4+4*K)^(2*n) * R^(2*n-2) := by
  letI : NeZero n := ⟨by omega⟩
  have hR' := zero_lt_one.trans_le hR
  let N := ⌈R⌉₊
  let z (p : ι × ℕ) := (R+(p.2:ℝ)) • θ p.1
  let y (w : (ι × ℕ) × ℕ) := z w.1 + ((4*K+1)*(w.2:ℝ)) • ξ
  have hz : ∀ p ∈ s ×ˢ range N, |⟪ξ, z p⟫_ℝ| ≤ 2*K := by
    rintro ⟨i,k⟩ hp
    obtain ⟨hi,hk⟩ := mem_product.mp hp
    have hk' : (k:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp hk)
    change |⟪ξ, (R+(k:ℝ)) • θ i⟫_ℝ| ≤ 2*K
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R+(k:ℝ))]
    calc
      _ ≤ 2*R*(K/R) := mul_le_mul (by linarith) (hband i hi) (abs_nonneg _) (by positivity)
      _ = 2*K := by field_simp; ring
  have hs : ∀ w ∈ (s ×ˢ range N) ×ˢ range N, ∀ w' ∈ (s ×ˢ range N) ×ˢ range N,
      w ≠ w' → 1/2 ≤ ‖y w - y w'‖ := by
    rintro ⟨p,a⟩ hp ⟨q,b⟩ hq hne
    obtain ⟨hp',_⟩ := mem_product.mp hp
    obtain ⟨hq',_⟩ := mem_product.mp hq
    rcases lt_trichotomy a b with h|rfl|h
    · exact shift_sep hξ (hz p hp') (hz q hq') hK h
    · have hpq : p ≠ q := fun e => hne (by rw [e])
      simp only [y, add_sub_add_right_eq_sub]
      exact radial_sep (k := p.2) (l := q.2) hR hθ hsep
        (mem_product.mp hp').1 (mem_product.mp hq').1 hpq
    · rw [norm_sub_rev]
      exact shift_sep hξ (hz q hq') (hz p hp') hK h
  have ht : 0 ≤ (3+4*K)*R := by positivity
  have hx : ∀ w ∈ (s ×ˢ range N) ×ˢ range N, ‖0 - y w‖ ≤ 2*((3+4*K)*R)+1 := by
    rintro ⟨⟨i,k⟩,a⟩ hw
    obtain ⟨hp,ha⟩ := mem_product.mp hw
    obtain ⟨hi,hk⟩ := mem_product.mp hp
    have hk' : (k:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp hk)
    have ha' : (a:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp ha)
    have h := mul_le_mul_of_nonneg_left ha'.le (by positivity : 0 ≤ 4*K+1)
    rw [zero_sub, norm_neg]
    change ‖(R+(k:ℝ)) • θ i + ((4*K+1)*(a:ℝ)) • ξ‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ R+(k:ℝ)),
        norm_smul_of_nonneg (by positivity : 0 ≤ (4*K+1)*(a:ℝ)), hθ i hi, hξ]
    linarith only [h, hk', ht]
  have hu := ambient ht 0 y hs hx
  rw [card_product, card_product, card_range, Nat.cast_mul, Nat.cast_mul,
      BargmannInput.dim] at hu
  apply (mul_le_mul_right (by positivity : 0 < R^2)).mp
  rw [mul_assoc _ (R^(2*n-2)) (R^2), ← pow_add, Nat.sub_add_cancel (show 2 ≤ 2*n by omega)]
  calc
    (s.card : ℝ) * R^2 ≤ (s.card : ℝ) * (N:ℝ) * (N:ℝ) := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.le_ceil R) (Nat.cast_nonneg _))
        (Nat.le_ceil R) hR'.le (by positivity)
    _ ≤ 12^(2*n) * (1+(3+4*K)*R)^(2*n) := hu
    _ ≤ _ := by
      rw [mul_assoc (12 ^ (2*n) : ℝ), ← mul_pow (4+4*K) R]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hR]) _) (by positivity)

/-- Separation-scale form. No upper bound on K or smallness condition
on the product K*r is required. -/
theorem band_count {n : ℕ} (hn : 2 ≤ n) (hK : 0 ≤ K)
    {θ : ι → Source n} {ξ : Source n} (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : ‖ξ‖ = 1) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ ‖θ i - θ j‖)
    (hband : ∀ i ∈ s, |⟪ξ, θ i⟫_ℝ| ≤ K*r) :
    (s.card : ℝ) ≤ 12^(2*n) * (4+4*K)^(2*n) * (1/r)^(2*n-2) := by
  apply band_count_inv hn hK (one_le_one_div hr hr1) hξ hθ
  · simpa only [one_div_one_div] using hsep
  · simpa only [div_div_eq_mul_div, div_one] using hband

end SedenionicHopf.SpherePacking
