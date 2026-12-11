import SedenionicHopf.OuterProjectionSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence in `L²` and bounded exponential multipliers

The constant term of the exponential is removed before summing so every
partial sum is in `L²` and inherits the same half-space Fourier support.
-/

namespace SedenionicHopf.OuterProjectionLimit

open MeasureTheory Filter OuterProjectionSupport
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- Dominated convergence for differences of complex `L²` representatives. -/
theorem dominated {u : ℕ → L²} {f : L²} {B : V → ℝ} (hB : MemLp B 2 volume)
    (hb : ∀ n, ∀ᵐ x, ‖u n x - f x‖ ≤ B x)
    (ht : ∀ᵐ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) : Tendsto u atTop (𝓝 f) := by
  have he (n : ℕ) : ‖u n - f‖ ^ 2 = ∫ x, ‖u n x - f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) f] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Pi.sub_apply]
  have hi : Tendsto (fun n ↦ ∫ x, ‖u n x - f x‖ ^ 2) atTop (𝓝 (∫ _ : V, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ B x ^ 2) ?_ hB.integrable_sq ?_ ?_
    · intro n
      exact ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable f)).norm.pow 2
    · intro n
      filter_upwards [hb n] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
    · filter_upwards [ht] with x hx
      simpa using ((hx.sub_const (f x)).norm.pow 2)
  simp only [integral_zero, ← he] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hi.sqrt

private theorem exp_tail (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range (n+1), z ^ k / k.factorial‖ ≤
      Real.exp ‖z‖ * ‖z‖ := by
  apply (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z (n+1)).trans
  have hs : 1 ≤ ∑ k ∈ Finset.range (n+1), ‖z‖ ^ k / k.factorial := by
    rw [Finset.sum_range_succ']
    simpa using (Finset.sum_nonneg (s := Finset.range n)
      (f := fun i ↦ ‖z‖ ^ (i+1) / ((i+1).factorial : ℝ)) (fun _ _ ↦ by positivity))
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-‖z‖)) (Real.exp_pos ‖z‖).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

private theorem power {θ : V} {f : L²} {C : ℝ}
    (hs : Supported θ 0 f) (hb : ∀ᵐ x, ‖f x‖ ≤ C) (n : ℕ) :
    ∃ g : L², Supported θ 0 g ∧ ∀ᵐ x, g x = f x ^ (n+1) := by
  induction n with
  | zero => exact ⟨f, hs, Eventually.of_forall (fun x ↦ (pow_one _).symm)⟩
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := ih
    have hm : MemLp (fun x ↦ g x * f x) 2 volume := by
      refine ((Lp.memLp g).norm.const_mul C).of_le
        ((Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable f)) ?_
      filter_upwards [hb] with x hx
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (le_abs_self _)
    refine ⟨hm.toLp _, ?_, ?_⟩
    · simpa only [zero_add] using hg.mul hs hm.coeFn_toLp
    · filter_upwards [hm.coeFn_toLp, he] with x h₁ h₂
      rw [h₁, h₂, pow_succ (f x) (n+1)]

private theorem partial_sum {θ : V} {f : L²} {C : ℝ}
    (hs : Supported θ 0 f) (hb : ∀ᵐ x, ‖f x‖ ≤ C) (n : ℕ) :
    ∃ p : L², Supported θ 0 p ∧ ∀ᵐ x, p x =
      (∑ k ∈ Finset.range (n+1), f x ^ k / k.factorial) - 1 := by
  induction n with
  | zero =>
    refine ⟨0, supported_zero θ 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    simp [hx]
  | succ n ih =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨q, hq, hq'⟩ := power hs hb n
    let c := ((n+1).factorial : ℂ)⁻¹
    refine ⟨p + c • q, hp.add (hq.smul c), ?_⟩
    filter_upwards [Lp.coeFn_add p (c • q), Lp.coeFn_smul c q, he, hq'] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, Finset.sum_range_succ _ (n+1),
      smul_eq_mul, div_eq_mul_inv]
    unfold c
    ring

/-- Exponentiation preserves nonnegative frequencies for bounded input. -/
theorem exp_bounded {θ : V} {f g : L²} {C : ℝ} (hs : Supported θ 0 f)
    (hb : ∀ᵐ x, ‖f x‖ ≤ C) (he : ∀ᵐ x, g x = Complex.exp (f x) - 1) :
    Supported θ 0 g := by
  choose u hu hu' using partial_sum hs hb
  apply supported_limit hu
  apply dominated ((Lp.memLp f).norm.const_mul (Real.exp C))
  · intro n
    filter_upwards [hu' n, hb, he] with x hx hc hg
    rw [hx, hg, sub_sub_sub_cancel_right, norm_sub_rev]
    exact (exp_tail (f x) n).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hc) (norm_nonneg _))
  · filter_upwards [ae_all_iff.mpr hu', he] with x hx hg
    simp only [hx, hg]
    have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f x ^ k / k.factorial)
        atTop (𝓝 (Complex.exp (f x))) := (f x).exp'.tendsto_limit
    exact (ht.comp (tendsto_add_atTop_nat 1)).sub_const 1

end SedenionicHopf.OuterProjectionLimit
