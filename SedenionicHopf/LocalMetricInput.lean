import SedenionicHopf.MetricDiscrepancy
import SedenionicHopf.Chapter20MeanDeficit

/-!
# Integral hypotheses in Lemma 20.8

For the quadratic input the Hilbert--Schmidt discrepancy itself controls
every directional error and the absolute trace deficit. For the other
inputs the unnormalized absolute trace works, by positivity in the
contractive case and the scalar identity in dimension one.
-/

namespace SedenionicHopf.LocalMetricInput

open Set MeasureTheory
open EuclideanWirtinger UniformProjectiveChart ProjectiveHolomorphic ProjectiveMetric
  HermitianTraceBound MetricDiscrepancy

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The three alternatives of the local reduction. Integrability is
explicit because a Lean integral defaults to zero if it is undefined. -/
def Hypothesis {n d : ℕ} (f : Source n → Projectivization ℂ (Source d))
    (U : Set (Source n)) (η : ℝ) : Prop :=
  (IntegrableOn (fun x => hs f x ^ 2) U ∧
    Real.sqrt ((∫ x in U, hs f x ^ 2) / volume.real U) ≤ η) ∨
  (IntegrableOn (fun x => |projectiveDeficit f x|) U ∧
    (∫ x in U, |projectiveDeficit f x|) / volume.real U ≤ η ∧
    ((∀ x ∈ U, HasContractiveMetricAt f x) ∨ n = 1))

/-- The normalized trace cannot exceed the Hilbert--Schmidt norm in
absolute value. This estimate requires no sign hypothesis. -/
theorem abs_deficit_le_hs {n d : ℕ} [NeZero n]
    {f : Source n → Projectivization ℂ (Source d)} {x : Source n}
    (hf : HasHolomorphicLiftAt f x) : |projectiveDeficit f x| ≤ hs f x := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply (mul_le_mul_left hn).mp
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, projectiveDeficit,
    ← traceDeficit_eq_mul_energyDeficit, traceDeficit]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb (j : Fin n) :
      |1 - DirectionalFubiniStudy.directionalMetric (canonicalLift f x) x
        (EuclideanSpace.single j (1 : ℂ))| ≤ hs f x := by
    rw [abs_sub_comm]
    simpa only [EuclideanSpace.norm_single, norm_one, one_pow, projectiveDirectionalMetric] using
      abs_directional_le_hs hf (EuclideanSpace.single j (1 : ℂ)) (by simp)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)).trans_eq (by simp)

/-- In dimension one the scalar discrepancy gives the exact matrix norm. -/
theorem hs_one {d : ℕ} {f : Source 1 → Projectivization ℂ (Source d)} {x : Source 1}
    (hf : HasHolomorphicLiftAt f x) : hs f x = |projectiveDeficit f x| := by
  rw [hs, Fintype.sum_unique, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _), form_self hf,
    Complex.norm_real, Real.norm_eq_abs, projectiveDeficit, energyDensity, Fintype.sum_unique,
    EuclideanSpace.norm_single, norm_one, one_pow, Nat.cast_one, div_one, abs_sub_comm]
  rfl

/-- Positivity of the integrated square about the mean gives the RMS
comparison, including the case of mean square zero. -/
theorem mean_le_rms {n : ℕ} {U : Set (Source n)} {g : Source n → ℝ}
    (hu : MeasurableSet U) (hfin : volume U < ⊤) (hpos : 0 < volume.real U)
    (hc : ContinuousOn g U) (hg : ∀ x, 0 ≤ g x)
    (h2 : IntegrableOn (fun x => g x ^ 2) U) :
    IntegrableOn g U ∧
      (∫ x in U, g x) / volume.real U ≤ Real.sqrt ((∫ x in U, g x ^ 2) / volume.real U) := by
  have hi (a : ℝ) : Integrable (fun _ => a) (volume.restrict U) :=
    integrableOn_const.mpr (.inr hfin)
  have h2' : Integrable (fun x => g x ^ 2) (volume.restrict U) := h2
  have h1 : Integrable g (volume.restrict U) := by
    apply (h2'.add (hi 1)).mono' (hc.aestronglyMeasurable hu)
    exact Filter.Eventually.of_forall fun x => by
      change ‖g x‖ ≤ g x ^ 2 + 1
      rw [Real.norm_of_nonneg (hg x)]
      nlinarith [sq_nonneg (g x - 1)]
  let m := (∫ x in U, g x) / volume.real U
  have hm : 0 ≤ m := div_nonneg (integral_nonneg hg) hpos.le
  refine ⟨h1, (Real.le_sqrt hm (div_nonneg (integral_nonneg (fun x => sq_nonneg _)) hpos.le)).mpr ?_⟩
  have hv : 0 ≤ ∫ x in U, g x ^ 2 - 2 * m * g x + m ^ 2 := by
    apply integral_nonneg
    intro x
    change 0 ≤ g x ^ 2 - 2 * m * g x + m ^ 2
    nlinarith [sq_nonneg (g x - m)]
  have hsub : Integrable (fun x => g x ^ 2 - 2 * m * g x) (volume.restrict U) :=
    h2'.sub (h1.const_mul (2 * m))
  rw [integral_add hsub (hi (m ^ 2)),
    integral_sub h2' (h1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul] at hv
  have he : (∫ x in U, g x) = m * volume.real U := (div_mul_cancel₀ _ hpos.ne').symm
  rw [he] at hv
  exact (le_div_iff₀ hpos).mpr (by linarith only [hv])

/-- One continuous integrable function controls both the absolute energy
deficit and all directional discrepancies simultaneously. -/
theorem majorant {n d : ℕ} [NeZero n] {f : Source n → Projectivization ℂ (Source d)}
    {U : Set (Source n)} {η : ℝ} (hu : MeasurableSet U) (hfin : volume U < ⊤)
    (hpos : 0 < volume.real U) (hf : ∀ x ∈ U, HasHolomorphicLiftAt f x)
    (hη : 0 ≤ η) (h : Hypothesis f U η) :
    ∃ g : Source n → ℝ, ContinuousOn g U ∧ IntegrableOn g U ∧
      (∀ x ∈ U, |projectiveDeficit f x| ≤ g x) ∧
      (∀ x ∈ U, ∀ v : Source n, ‖v‖ ≤ 1 → |projectiveDirectionalMetric f x v - ‖v‖ ^ 2| ≤ g x) ∧
      (∫ x in U, g x) / volume.real U ≤ n * η := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases h with ⟨hi, hmean⟩ | ⟨hi, hmean, hc⟩
  · have hc := continuousOn_hs hf
    obtain ⟨hi', hm⟩ := mean_le_rms hu hfin hpos hc (hs_nonneg f) hi
    exact ⟨hs f, hc, hi', fun x hx => abs_deficit_le_hs (hf x hx),
      fun x hx => abs_directional_le_hs (hf x hx),
      hm.trans (hmean.trans (le_mul_of_one_le_left hη hn))⟩
  · have hcont : ContinuousOn (projectiveDeficit f) U := fun x hx =>
      (analyticAt_projectiveDeficit (hf x hx)).continuousAt.continuousWithinAt
    refine ⟨fun x => n * |projectiveDeficit f x|, continuousOn_const.mul hcont.abs,
      Integrable.const_mul hi _, fun x _ => le_mul_of_one_le_left (abs_nonneg _) hn, ?_, ?_⟩
    · intro x hx v hv
      rcases hc with hc | rfl
      · exact abs_directional_le_trace (hc x hx) v hv
      · simp only [Nat.cast_one, one_mul, ← hs_one (hf x hx)]
        exact abs_directional_le_hs (hf x hx) v hv
    · rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)

end
end SedenionicHopf.LocalMetricInput
