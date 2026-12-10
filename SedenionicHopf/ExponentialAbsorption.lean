import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Absorbing the polynomial error in Chapter 20

The inequalities are consequences of the actual limit of a real power
times a decaying exponential. In particular, the target-dimension
threshold is obtained from `d^(1/n) → +∞`; no eventual inequality is an
input assumption.
-/

namespace SedenionicHopf.ExponentialAbsorption

open Filter
open scoped Topology

noncomputable section

/-- Any fixed real-power factor is absorbed by a strictly slower
exponential. The exponent `s` may be any real number. -/
theorem eventually_rpow_mul_exp_le (C s : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ Q : ℝ in atTop,
      C * Q ^ s * Real.exp (-b * Q) ≤ Real.exp (-a * Q) := by
  have ht : Tendsto (fun Q : ℝ => C * (Q ^ s * Real.exp (-(b - a) * Q)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      s (b - a) (sub_pos.mpr hab)).const_mul C
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he] with Q hQ
  calc
    C * Q ^ s * Real.exp (-b * Q) =
        (C * (Q ^ s * Real.exp (-(b - a) * Q))) * Real.exp (-a * Q) := by
      rw [show -b * Q = -(b - a) * Q + -a * Q by ring, Real.exp_add]
      ring
    _ ≤ 1 * Real.exp (-a * Q) :=
      mul_le_mul_of_nonneg_right hQ.le (Real.exp_pos _).le
    _ = Real.exp (-a * Q) := one_mul _

/-- The literal natural-power specialization. -/
theorem eventually_pow_mul_exp_le (C : ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ Q : ℝ in atTop,
      C * Q ^ k * Real.exp (-b * Q) ≤ Real.exp (-a * Q) := by
  simpa only [Real.rpow_natCast] using eventually_rpow_mul_exp_le C (k : ℝ) hab

/-- A real threshold at least one, exposing the eventual quantifiers. -/
theorem exists_rpow_exp_threshold (C s : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ Q₀ : ℝ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀,
      C * Q ^ s * Real.exp (-b * Q) ≤ Real.exp (-a * Q) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_rpow_mul_exp_le C s hab)
  exact ⟨max 1 Q₀, le_max_left _ _, fun Q hQ => hQ₀ Q ((le_max_right _ _).trans hQ)⟩

/-- The actual target-dimension scale in Chapter 20. -/
def dimensionScale (n d : ℕ) : ℝ := (d : ℝ) ^ (1 / (n : ℝ))

theorem dimensionScale_pos (n : ℕ) {d : ℕ} (hd : 0 < d) :
    0 < dimensionScale n d :=
  Real.rpow_pos_of_pos (by exact_mod_cast hd) _

/-- For positive source dimension, the target-dimension scale tends to
positive infinity along the natural target dimensions. -/
theorem tendsto_dimensionScale (n : ℕ) (hn : 0 < n) :
    Tendsto (dimensionScale n) atTop atTop := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (tendsto_rpow_atTop (show 0 < 1 / (n : ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop

/-- A natural target-dimension threshold, independent of any chosen lift
or projective map. -/
theorem exists_dimension_threshold (n : ℕ) (hn : 0 < n) (C s : ℝ)
    {a b : ℝ} (hab : a < b) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀,
      C * dimensionScale n d ^ s * Real.exp (-b * dimensionScale n d) ≤
        Real.exp (-a * dimensionScale n d) := by
  have he := (tendsto_dimensionScale n hn).eventually
    (eventually_rpow_mul_exp_le C s hab)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp he
  exact ⟨max 1 d₀, le_max_left _ _, fun d hd => hd₀ d ((le_max_right _ _).trans hd)⟩

/-- A common polynomial-exponential bound for an arbitrary family yields
a common target-dimension threshold. The threshold is chosen before the
family member, as required for the uniform gauge estimate. -/
theorem exists_uniform_family_threshold {ι : Type*} (n : ℕ) (hn : 0 < n)
    (C s : ℝ) {a b : ℝ} (hab : a < b) {error : ι → ℕ → ℝ} {dmin : ℕ}
    (hBound : ∀ d ≥ dmin, ∀ i,
      error i d ≤ C * dimensionScale n d ^ s * Real.exp (-b * dimensionScale n d)) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ dmin ≤ d₀ ∧ ∀ d ≥ d₀, ∀ i,
      error i d ≤ Real.exp (-a * dimensionScale n d) := by
  obtain ⟨d₁, hd₁, hAbsorb⟩ := exists_dimension_threshold n hn C s hab
  refine ⟨max dmin d₁, hd₁.trans (le_max_right _ _), le_max_left _ _, ?_⟩
  intro d hd i
  exact (hBound d ((le_max_left _ _).trans hd) i).trans
    (hAbsorb d ((le_max_right _ _).trans hd))

end
end SedenionicHopf.ExponentialAbsorption
