import SedenionicHopf.PiBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integer comparison for the width in Corollary 20.21a

The input is a rational number a/b. After enclosing π and √3, only
two comparisons of natural numbers involving a and b remain.
-/

namespace SedenionicHopf.RationalWidth

open PiBracket
open scoped Real

noncomputable section

/-- Integer part of √3 times 10^160. -/
def H : ℕ :=
  17320508075688772935274463415058723669428052538103806280558069794519330169088000370811461867572485756756261414154067030299699450949989524788116555120943736485280

/-- Left endpoint at scale 10^124. -/
def A : ℕ := 61898611961983657065640

theorem sqrt_bounds :
    (H:ℝ) ≤ √3 * 10^160 ∧ √3 * 10^160 ≤ ((H+1:ℕ):ℝ) := by
  have hl : H^2 ≤ 3 * (10^160)^2 := by decide +kernel
  have hu : 3 * (10^160)^2 ≤ (H+1)^2 := by decide +kernel
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact_mod_cast hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact_mod_cast hu

theorem ratio :
    ((N:ℝ) * 10^25) / ((H+1:ℕ):ℝ) ≤ π / √3 ∧
    π / √3 ≤ (((N+1:ℕ):ℝ) * 10^25) / H := by
  have hh : 0 < H := by decide +kernel
  have he : π / √3 = π * 10^160 / (√3 * 10^160) := by
    rw [mul_div_mul_right _ _ (by positivity)]
  have hl := (div_le_iff₀ (by positivity)).mp PiBracket.bounds.1
  have hu := (le_div_iff₀ (by positivity)).mp PiBracket.bounds.2
  have hm : π * 10^160 = π * 10^135 * 10^25 := by ring
  rw [he,hm]
  exact ⟨div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hl (by positivity))
    (by positivity) sqrt_bounds.2,
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hu (by positivity))
      (by positivity) sqrt_bounds.1⟩

private theorem compare {a b M L U h k S x : ℝ} (hb : 0 < b) (hh : 0 < h) (hk : 0 < k)
    (hs : 0 ≤ S) (hx : L/k ≤ x ∧ x ≤ U/h)
    (lo : (M*h + S*U)*b < S*a*h) (hi : S*a*k < ((M+1)*k + S*L)*b) :
    M < S * (a/b - x) ∧ S * (a/b - x) < M+1 := by
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hs)
    field_simp
    rw [lt_div_iff₀ (by positivity)]
    linarith only [lo]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _) hs) ?_
    field_simp
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hi]

/-- The two tests use only multiplication, addition and comparison of naturals. -/
theorem of_cross {a b : ℕ} (hb : 0 < b)
    (lo : (A*H + 10^124*((N+1)*10^25))*b < 10^124*a*H)
    (hi : 10^124*a*(H+1) < ((A+1)*(H+1) + 10^124*(N*10^25))*b) :
    (A:ℝ) < 10^124 * ((a:ℝ)/b - π/√3) ∧ 10^124 * ((a:ℝ)/b - π/√3) < (A:ℝ)+1 := by
  have hh : 0 < H := by decide +kernel
  exact compare (by positivity) (by positivity) (by positivity) (by positivity) ratio
    (by exact_mod_cast lo) (by exact_mod_cast hi)

theorem tolerance {δ : ℝ}
    (h : (A:ℝ) < 10^124 * δ ∧ 10^124 * δ < (A:ℝ)+1) :
    0 < δ ∧ δ < 6.19 / 10^102 ∧ δ < 1 / 10^100 := by
  unfold A at h
  norm_num at h
  exact ⟨by linarith,by linarith,by linarith⟩

end
end SedenionicHopf.RationalWidth
