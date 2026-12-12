import SedenionicHopf.FourierTestMargin
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Sign and origin ratio for the degree-167 planar test in Lemma 20.21

The finite sign checks concern G and H before multiplication by the
node factors. The scaled Fourier identity is a separate hypothesis.
We work with the literal Fourier integral and the exponent used by
the transfer theorem.
-/

namespace SedenionicHopf.RationalSign

open EuclideanWirtinger FourierPositive FourierTestMargin
open scoped Real FourierTransform Polynomial

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {A B : ℝ} {D G H : ℝ → ℝ}

def ell (A B t : ℝ) := A - B * t

def P (A B : ℝ) (D G : ℝ → ℝ) (t : ℝ) := ell A B t * D t * G t

def Q (A B : ℝ) (D H : ℝ → ℝ) (t : ℝ) := ell A B t ^ 2 * D t * H t

def primal (a : ℝ) (p : ℝ → ℝ) (x : E) : ℂ :=
  ((Real.exp (-a * ‖x‖ ^ 2 / 2) * p (a * ‖x‖ ^ 2) / p 0 : ℝ) : ℂ)

def dual (a : ℝ) (p q : ℝ → ℝ) (ξ : E) : ℂ :=
  ((2 * π / (a * p 0) * Real.exp (-2 * π ^ 2 * ‖ξ‖ ^ 2 / a) *
    q (4 * π ^ 2 * ‖ξ‖ ^ 2 / a) : ℝ) : ℂ)

/-- The double nodes are harmless at every radius, including zero. -/
theorem square_nodes (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q) (hA : 0 < A) (B : ℝ) :
    let d := fun t : ℝ => ∏ q ∈ s, (A * q - B * t) ^ 2
    (∀ t, 0 ≤ d t) ∧ 0 < d 0 := by
  intro d
  refine ⟨fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _, ?_⟩
  refine Finset.prod_pos fun q hq => ?_
  rw [mul_zero, sub_zero]
  exact pow_pos (mul_pos hA (Nat.cast_pos.mpr (hs q hq))) _

/-- Strict positivity at zero uses the constant coefficient. -/
theorem polynomial_pos {p : ℝ[X]} {m : ℕ} (hd : p.natDegree ≤ m)
    (hc : ∀ j ≤ m, 0 < p.coeff j) {t : ℝ} (ht : 0 ≤ t) :
    0 < p.eval t := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le (pow_nonneg ht _)
  · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simpa using hc 0 (Nat.zero_le m)⟩

/-- The 85 shifted coefficients and 84 unshifted coefficients in the
rational computation imply the two signs used on the half-lines. -/
theorem coefficient_signs (a : ℝ) (g h : ℝ[X])
    (hg : g.natDegree ≤ 84) (hh : h.natDegree ≤ 83)
    (hc : ∀ j ≤ 84, 0 < (g.comp (Polynomial.C a + Polynomial.X)).coeff j)
    (hd : ∀ j ≤ 83, 0 < h.coeff j) :
    (∀ t : ℝ, 0 ≤ t → 0 < g.eval (a+t)) ∧ (∀ t : ℝ, 0 ≤ t → 0 < h.eval t) := by
  have hdg : (g.comp (Polynomial.C a + Polynomial.X)).natDegree ≤ 84 := by
    simpa [Polynomial.natDegree_comp,add_comm] using hg
  refine ⟨fun t ht => ?_, fun _ ht => polynomial_pos hh hd ht⟩
  simpa only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
    using polynomial_pos hdg hc ht

/-- Reduction of both polynomial signs without assuming the sign of
either the physical test or its transform. -/
theorem signs (hA : 0 < A) (hB : 0 < B) (hD : ∀ t, 0 ≤ D t) (hD0 : 0 < D 0)
    (hG0 : 0 < G 0) (hG : ∀ t, 0 ≤ t → 0 < G (A/B+t)) (hH : ∀ t, 0 ≤ t → 0 < H t) :
    0 < P A B D G 0 ∧ 0 < Q A B D H 0 ∧
      (∀ t, A/B ≤ t → P A B D G t ≤ 0) ∧ (∀ t, 0 ≤ t → 0 ≤ Q A B D H t) := by
  have he : ell A B 0 = A := by simp [ell]
  refine ⟨?_,?_,?_,?_⟩
  · rw [P, he]
    exact mul_pos (mul_pos hA hD0) hG0
  · rw [Q, he]
    exact mul_pos (mul_pos (pow_pos hA _) hD0) (hH _ le_rfl)
  · intro t ht
    have hg := hG (t-A/B) (sub_nonneg.mpr ht)
    rw [add_sub_cancel] at hg
    have hl : ell A B t ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hB).mp ht |>.trans_eq (mul_comm _ _))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hl (hD _)) hg.le
  · intro t ht
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hD _)) (hH _ ht).le

/-- Admissibility, radiality, normalization and the exact exponent
follow from the two scaled formulas in the manuscript. -/
theorem admissible_of_pair (hA : 0 < A) (hB : 0 < B) (hD : ∀ t, 0 ≤ D t) (hD0 : 0 < D 0)
    (hG0 : 0 < G 0) (hG : ∀ t, 0 ≤ t → 0 < G (A/B+t)) (hH : ∀ t, 0 ≤ t → 0 < H t)
    {f : SchwartzMap E ℂ} (hf : ∀ x, f x = primal (A/B) (P A B D G) x)
    (hF : ∀ ξ, 𝓕 f ξ = dual (A/B) (P A B D G) (Q A B D H) ξ) :
    HasNonnegativeFourier f ∧ 0 < (𝓕 f 0).re ∧
      (∀ x, (f x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (f x).re = r ‖x‖) ∧ (f 0).re = 1 ∧
      exponent f = G 0 / (4 * B * H 0) := by
  obtain ⟨hp,hq,hp',hq'⟩ := signs hA hB hD hD0 hG0 hG hH
  have ha := div_pos hA hB
  have h₀ : (f 0).re = 1 := by simp [hf,primal,hp.ne']
  have h₁ : (𝓕 f 0).re = 2 * π / (A/B * P A B D G 0) * Q A B D H 0 := by
    rw [hF,dual,Complex.ofReal_re]
    simp
  refine ⟨?_,?_,?_,?_,?_,h₀,?_⟩
  · intro ξ
    rw [hF,dual,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,mul_nonneg (by positivity) (hq' _ (by positivity))⟩
  · rw [h₁]
    positivity
  · intro x
    rw [hf,primal,Complex.ofReal_im]
  · intro x hx
    rw [hf,primal,Complex.ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hp' _ (le_mul_of_one_le_right ha.le (one_le_pow₀ hx)))) hp.le
  · refine ⟨fun r => Real.exp (-(A/B) * r ^ 2 / 2) * P A B D G (A/B * r ^ 2) /
      P A B D G 0,fun x => ?_⟩
    rw [hf,primal,Complex.ofReal_re]
  · rw [exponent,h₀,h₁,Nat.cast_one,div_one,Real.rpow_one]
    simp only [P,Q,ell,mul_zero,sub_zero]
    have hH0 := hH 0 le_rfl
    have hπ := Real.pi_pos
    field_simp
    ring

theorem admissible (hA : 0 < A) (hB : 0 < B) (hD : ∀ t, 0 ≤ D t) (hD0 : 0 < D 0)
    (hG0 : 0 < G 0) (hG : ∀ t, 0 ≤ t → 0 < G (A/B+t)) (hH : ∀ t, 0 ≤ t → 0 < H t)
    {f : SchwartzMap E ℂ} (hf : ∀ x, f x = primal (A/B) (P A B D G) x)
    (hF : ∀ ξ, 𝓕 f ξ = dual (A/B) (P A B D G) (Q A B D H) ξ) :
    ∃ a : SchwartzMap E ℂ, HasNonnegativeFourier a ∧ 0 < (𝓕 a 0).re ∧
      (∀ x, (a x).im = 0) ∧ (∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) ∧
      (∃ r : ℝ → ℝ, ∀ x, (a x).re = r ‖x‖) ∧ (a 0).re = 1 ∧
      exponent a = G 0 / (4 * B * H 0) :=
  ⟨f, admissible_of_pair hA hB hD hD0 hG0 hG hH hf hF⟩

end
end SedenionicHopf.RationalSign
