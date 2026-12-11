import SedenionicHopf.MeanNorm

/-!
# Inverse Fourier witnesses in L¹ ∩ Lᵖ

Keep integrability for the ordinary Fourier integral and use the Lᵖ
norm for the quantitative estimates. Storing nonnegativity of the
real bound avoids an ambiguity at zero in the extended real norm.
-/

namespace SedenionicHopf.MomentAlgebra

open MeasureTheory EuclideanWirtinger
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {g h : Source n → ℂ} {p A B : ℝ}

def Bound (p : ℝ) (g : Source n → ℂ) (A : ℝ) : Prop :=
  ∃ f : Source n → ℂ, Integrable f ∧ 𝓕 f = g ∧
    eLpNorm f (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A ∧ 0 ≤ A

theorem nonneg (h : Bound p g A) : 0 ≤ A := by
  obtain ⟨_,_,_,_,ha⟩ := h
  exact ha

theorem weaken (h : Bound p g A) (hab : A ≤ B) : Bound p g B := by
  obtain ⟨f,hi,he,hl,ha⟩ := h
  exact ⟨f,hi,he,hl.trans (ENNReal.ofReal_le_ofReal hab),ha.trans hab⟩

theorem add (hp : 1 ≤ p) (hg : Bound p g A) (hh : Bound p h B) :
    Bound p (fun ξ => g ξ + h ξ) (A + B) := by
  obtain ⟨f,hf,rfl,hf',ha⟩ := hg
  obtain ⟨k,hk,rfl,hk',hb⟩ := hh
  refine ⟨fun x => f x + k x, hf.add hk, ?_, ?_, add_nonneg ha hb⟩
  · funext ξ
    simp only [Real.fourierIntegral_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hk)
  · have hp' : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    rw [ENNReal.ofReal_add ha hb]
    exact (eLpNorm_add_le hf.aestronglyMeasurable hk.aestronglyMeasurable hp').trans
      (add_le_add hf' hk')

theorem scale (a : ℝ) (ha : 0 ≤ a) (hg : Bound p g A) :
    Bound p (fun ξ => (a : ℂ) * g ξ) (a * A) := by
  obtain ⟨f,hf,rfl,hf',hA⟩ := hg
  refine ⟨fun x => (a : ℂ) * f x, hf.const_mul _, ?_, ?_, mul_nonneg ha hA⟩
  · funext ξ
    simp only [Real.fourierIntegral_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  · change eLpNorm ((a : ℂ) • f) _ _ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Complex.norm_real,
      Real.norm_of_nonneg ha, ENNReal.ofReal_mul ha]
    exact mul_le_mul_left' hf' _

theorem sum (hp : 1 ≤ p) {ι : Type*} [Fintype ι] {g : ι → Source n → ℂ}
    (hg : ∀ i, Bound p (g i) A) :
    Bound p (fun ξ => ∑ i, g i ξ) (Fintype.card ι * A) := by
  classical
  suffices ∀ s : Finset ι, Bound p (fun ξ => ∑ i ∈ s, g i ξ) (s.card * A) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, by simp,le_rfl⟩
    funext ξ
    simp [Real.fourierIntegral_eq]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_not_mem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm (↑s.card * A)]
    exact add hp (hg i) ih

end
end SedenionicHopf.MomentAlgebra
