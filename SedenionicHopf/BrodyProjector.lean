import SedenionicHopf.BrodyFourier

/-!
# Rank-one projectors in the Fourier test

The lift of the projective map may be chosen independently at each point.
Only its rank-one projector entries need to be continuous on the window.
-/

namespace SedenionicHopf.Brody

open MeasureTheory
open scoped ComplexConjugate BigOperators FourierTransform

/-- The real Hilbert–Schmidt pairing of two rank-one projectors equals the
squared overlap of their defining vectors, for arbitrary complex coordinates. -/
theorem rank_one_overlap {d : ℕ} (v w : Fin d → ℂ) :
    (∑ i, ∑ j, ((v i * conj (v j)).re * (w i * conj (w j)).re +
      (v i * conj (v j)).im * (w i * conj (w j)).im)) =
      Complex.normSq (∑ i, v i * conj (w i)) := by
  let t := fun i => v i * conj (w i)
  have entry (i j : Fin d) : (v i * conj (v j)).re * (w i * conj (w j)).re +
      (v i * conj (v j)).im * (w i * conj (w j)).im = (t i * conj (t j)).re := by
    simp [t, Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [entry]
  calc
    _ = ((∑ i, t i) * conj (∑ j, t j)).re := by
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_comm
    _ = _ := by rw [Complex.mul_conj]; rfl

/-- Reverse integral inequality in the planar proof of Theorem 20.5. The
window map incorporates the scale of the Fourier test. The unit vectors
may be arbitrary lifts; continuity is required only of the projector entries. -/
theorem fourier_projector_lower_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : C(X, FrequencyPlane))
    {a : FrequencyPlane → ℂ} {g : FrequencyPlane → ℝ}
    (ha : Continuous a) (hai : Integrable a) (hg : Integrable g)
    (hpos : ∀ w, 0 ≤ g w) (hhat : ∀ w, 𝓕 a w = (g w : ℂ))
    {d : ℕ} (hd : 0 < d) (v : X → Fin d → ℂ)
    (hunit : ∀ x, ∑ i, Complex.normSq (v x i) = 1)
    (hcont : ∀ i j, Continuous (fun x => v x i * conj (v x j))) :
    (∫ z : X × X, (a (p z.1 - p z.2)).re ∂μ.prod μ) / d ≤
      ∫ z : X × X, (a (p z.1 - p z.2)).re *
        Complex.normSq (∑ i, v z.1 i * conj (v z.2 i)) ∂μ.prod μ := by
  let re : Fin d → Fin d → C(X, ℝ) := fun i j =>
    ⟨_, Complex.continuous_re.comp (hcont i j)⟩
  let im : Fin d → Fin d → C(X, ℝ) := fun i j =>
    ⟨_, Complex.continuous_im.comp (hcont i j)⟩
  have ht : ∑ i, re i i = 1 := by
    ext x
    simp only [ContinuousMap.sum_apply, ContinuousMap.one_apply, re, ContinuousMap.coe_mk,
      Function.comp_apply, Complex.mul_conj, Complex.ofReal_re]
    exact hunit x
  have lower := fourier_trace_lower_bound μ p ha hai hg hpos hhat hd re im ht
  apply lower.trans_eq
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg ((a (p z.1 - p z.2)).re * ·) (rank_one_overlap (v z.1) (v z.2))

end SedenionicHopf.Brody
