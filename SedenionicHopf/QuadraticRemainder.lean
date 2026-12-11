import SedenionicHopf.PolarizedKernel
import SedenionicHopf.PolarizedSpan
import SedenionicHopf.ExponentialAbsorption
import SedenionicHopf.EuclideanWirtinger

/-!
# Removing the shortest shell from the second Gaussian moment

Local finiteness gives a strictly larger squared length off the
origin and shortest shell. After two derivatives the extra exponential
decay still saves one power of the degree.
-/

namespace SedenionicHopf.QuadraticRemainder

open Metric Set Filter Real EuclideanWirtinger PolarizedMultiplier
  PolarizedSpan PolarizedKernel PolarizedGaussian ExponentialAbsorption
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} (b : Basis ι ℝ (Source n)) {μ : ℝ}

/-- A positive gap in squared length immediately above the given shell. -/
theorem gap (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) (hs : ∀ r, r ∈ s ↔ ‖point b r‖ ^ 2 = μ) :
    ∃ ν : ℝ, μ < ν ∧ ∀ r, r ≠ 0 → r ∉ s → ν ≤ ‖point b r‖ ^ 2 := by
  have hj : Function.Injective (point b) := by
    intro i j hij
    apply (pointEquiv b).injective
    exact Subtype.ext (by simpa only [coe_pointEquiv] using hij)
  have h := ZSpan.setFinite_inter b
    (isBounded_closedBall (x := (0 : Source n)) (r := √(μ+1)))
  have hf : {i | ‖point b i‖ ^ 2 ≤ μ + 1}.Finite := by
    refine (h.preimage hj.injOn).subset ?_
    intro i hi
    exact ⟨mem_closedBall_zero_iff.mpr ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hi),
      point_mem_span b i⟩
  have near : ∀ᶠ ν in 𝓝 μ, ∀ r, r ≠ 0 → r ∉ s → ν ≤ ‖point b r‖ ^ 2 := by
    have hh : ∀ᶠ ν in 𝓝 μ, ∀ r ∈ {i | ‖point b i‖ ^ 2 ≤ μ + 1},
        r ≠ 0 → r ∉ s → ν ≤ ‖point b r‖ ^ 2 := by
      refine hf.eventually_all.mpr ?_
      intro r _
      by_cases hr : r ≠ 0 ∧ r ∉ s
      · have he := lt_of_le_of_ne (hmin r hr.1) (fun h => hr.2 ((hs r).mpr h.symm))
        filter_upwards [gt_mem_nhds he] with ν hν
        exact fun _ _ => le_of_lt hν
      · exact Eventually.of_forall (fun _ h1 h2 => (hr ⟨h1,h2⟩).elim)
    filter_upwards [hh, gt_mem_nhds (show μ < μ + 1 by linarith)] with ν hν hν'
    intro r hr hr'
    rcases le_total (‖point b r‖ ^ 2) (μ + 1) with he|he
    · exact hν r he hr hr'
    · exact le_trans (le_of_lt hν') he
  have hr : ∀ᶠ ν in 𝓝[>] μ, μ < ν := self_mem_nhdsWithin
  exact (hr.and (near.filter_mono nhdsWithin_le_nhds)).exists

private theorem gaussian {ν x q : ℝ} (hs : ν ≤ x) (hq : 1 ≤ q) :
    exp (-(π * q / 2) * x) ≤ exp (-(π / 2) * x) *
      (exp (π * ν / 2) * exp (-(π * ν / 2) * q)) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hq)) (sub_nonneg.mpr hs)]

private theorem off_shell (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) {ν q : ℝ} (hgap : ∀ r, r ≠ 0 → r ∉ s → ν ≤ ‖point b r‖ ^ 2)
    (hq : 1 ≤ q) (c phase freq : (ι → ℤ) → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (hf : ∀ i, |freq i| ≤ ‖point b i‖) :
    |moment (point b) q 2 c phase freq 0 - ∑ i ∈ s, mode (point b) q 2 c phase freq i 0| ≤
      tailConst (point b) ν 2 * q ^ 2 * exp (-(π * ν / 2) * q) := by
  classical
  have hq0 := zero_lt_one.trans_le hq
  have hsep := point_separated hmin
  have hδ := Real.sqrt_pos.mpr hμ
  let f := fun i => mode (point b) q 2 c phase freq i 0
  let M := (2 * π) ^ 2 * exp (π * ν / 2) * q ^ 2 * exp (-(π * ν / 2) * q)
  let w := fun i => ‖point b i‖ ^ 2 * exp (-(π / 2) * ‖point b i‖ ^ 2)
  let u := fun i => if i ∈ s then f i else 0
  have hu : HasSum u (∑ i ∈ s, f i) := by
    simpa only [u, Finset.sum_ite_mem, Finset.inter_self] using
      hasSum_sum_of_ne_finset_zero (f := u) (s := s) (fun i hi => if_neg hi)
  have hg := (summable_mode hδ hsep hq0 hc hf 2 phase 0).hasSum.sub hu
  have hw : Summable w := summable_weight hδ hsep (half_pos pi_pos) 2
  have hle (i) : ‖f i - u i‖ ≤ M * w i := by
    by_cases hi : i ∈ s
    · simp only [u, if_pos hi, sub_self, norm_zero]
      unfold M w
      positivity
    rw [show u i = 0 from if_neg hi, sub_zero]
    by_cases hz : i = 0
    · have h0 : point b 0 = 0 := (point_eq_zero b 0).mpr rfl
      have hf0 : freq 0 = 0 := abs_nonpos_iff.mp (by simpa [h0] using hf 0)
      simp [hz, f, mode, hf0, w, h0]
    refine (norm_mode_le hq0 hc hf 2 phase i 0).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gaussian (hgap i hz hi) hq) (sq_nonneg _))
        (sq_nonneg _)) ?_
    unfold M w
    exact le_of_eq (by ring)
  have hel : HasSum (fun i => f i - u i)
      (moment (point b) q 2 c phase freq 0 - ∑ i ∈ s, f i) := hg
  change |moment (point b) q 2 c phase freq 0 - ∑ i ∈ s, f i| ≤ _
  rw [← hel.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hel.summable.norm).trans
    ((hel.summable.norm.tsum_le_tsum hle (hw.mul_left M)).trans ?_)
  rw [tsum_mul_left, tailConst]
  unfold M w
  exact le_of_eq (by ring)

theorem remainder (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖ ^ 2)
    (s : Finset (ι → ℤ)) (hs : ∀ r, r ∈ s ↔ ‖point b r‖ ^ 2 = μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ c phase freq : (ι → ℤ) → ℝ,
      (∀ i, |c i| ≤ 1) → (∀ i, |freq i| ≤ ‖point b i‖) →
      |moment (point b) q 2 c phase freq 0 - ∑ i ∈ s, mode (point b) q 2 c phase freq i 0| ≤
        C * q * Real.exp (-(π * μ / 2) * (q : ℝ)) := by
  obtain ⟨ν,hν,hg⟩ := gap b hμ hmin s hs
  have h := eventually_pow_mul_exp_le (tailConst (point b) ν 2) 1
    (show π * μ / 2 < π * ν / 2 by gcongr)
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with q hh hq
  intro c phase freq hc hf
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  refine (off_shell b hμ hmin s hg hq' c phase freq hc hf).trans ?_
  rw [one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q))
  exact le_of_eq (by ring)

end
end SedenionicHopf.QuadraticRemainder
