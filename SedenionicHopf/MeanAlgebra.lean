import SedenionicHopf.MeanNorm

/-!
# Finite sums of inverse Fourier bounds
-/

namespace SedenionicHopf.MeanAlgebra

open MeasureTheory EuclideanWirtinger MeanNorm
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {g h : Source n → ℂ} {A B : ℝ}

theorem weaken (h : Bound g A) (hab : A ≤ B) : Bound g B := by
  obtain ⟨f,hi,he,hl⟩ := h
  exact ⟨f,hi,he,hl.trans hab⟩

theorem add (hg : Bound g A) (hh : Bound h B) :
    Bound (fun ξ => g ξ + h ξ) (A + B) := by
  obtain ⟨f,hf,rfl,hf'⟩ := hg
  obtain ⟨k,hk,rfl,hk'⟩ := hh
  refine ⟨fun x => f x + k x, hf.add hk, ?_, ?_⟩
  · funext ξ
    simp only [Real.fourierIntegral_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hk)
  · refine (integral_mono (hf.add hk).norm (hf.norm.add hk.norm)
      (fun x => norm_add_le (f x) (k x))).trans ?_
    simp only [Pi.add_apply, integral_add hf.norm hk.norm]
    exact add_le_add hf' hk'

theorem scale (a : ℝ) (ha : 0 ≤ a) (hg : Bound g A) :
    Bound (fun ξ => (a : ℂ) * g ξ) (a * A) := by
  obtain ⟨f,hf,rfl,hf'⟩ := hg
  refine ⟨fun x => (a : ℂ) * f x, hf.const_mul _, ?_, ?_⟩
  · funext ξ
    simp only [Real.fourierIntegral_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf' ha

theorem sum {ι : Type*} [Fintype ι] {g : ι → Source n → ℂ}
    (hg : ∀ i, Bound (g i) A) :
    Bound (fun ξ => ∑ i, g i ξ) (Fintype.card ι * A) := by
  classical
  suffices ∀ s : Finset ι, Bound (fun ξ => ∑ i ∈ s, g i ξ) (s.card * A) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, by simp⟩
    funext ξ
    simp [Real.fourierIntegral_eq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_not_mem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm (↑s.card * A)]
    exact add (hg i) ih

end
end SedenionicHopf.MeanAlgebra
