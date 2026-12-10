import SedenionicHopf.ConcentrationDensity

/-!
# Keeping the loss away from the maximizing frequency

Integrate the refined multiplier before discarding the part of the
annulus outside the old shell. The coefficient of the truncated
second moment is strictly positive in the application.
-/

namespace SedenionicHopf.ConcentrationIntegral

open MeasureTheory EuclideanWirtinger BargmannInput BargmannLinearization
  FourierPositive ConcentrationDensity WindowBand
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n d : ℕ} {a : SchwartzMap (Source n) ℂ}

private theorem integrate {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {U A : Set X} {f g w : X → ℝ} {H c t : ℝ}
    (hu : MeasurableSet U) (hsub : U ⊆ A) (hi : IntegrableOn g A ν)
    (hw : IntegrableOn (fun x => w x * g x) A ν) (hf : IntegrableOn f U ν)
    (ht : 0 ≤ t) (hn : ∀ x, 0 ≤ (H - c * w x) * g x)
    (hl : ∀ x ∈ U, f x ≤ t * ((H - c * w x) * g x)) :
    (∫ x in U, f x ∂ν) ≤ t * (H * (∫ x in A, g x ∂ν) - c * ∫ x in A, w x * g x ∂ν) := by
  let k (x : X) := (H - c * w x) * g x
  have hk : k = fun x => H * g x - c * (w x * g x) := by
    funext x; unfold k; rw [sub_mul, mul_assoc]
  have hik : IntegrableOn k A ν := by
    rw [hk]
    exact (hi.const_mul H).sub (hw.const_mul c)
  have hle : (∫ x in U, k x ∂ν) ≤ ∫ x in A, k x ∂ν :=
    setIntegral_mono_set hik (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
  have he : H * (∫ x in A, g x ∂ν) - c * (∫ x in A, w x * g x ∂ν) = ∫ x in A, k x ∂ν := by
    rw [hk, integral_sub (hi.const_mul H) (hw.const_mul c), integral_const_mul, integral_const_mul]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle ht)
  rw [← integral_const_mul]
  exact setIntegral_mono_on hf ((hik.mono_set hsub).const_mul t) hu hl

private theorem factors (F H w v c x y : ℝ) {E : ℝ} (hE : 0 < E) :
    v * (F * (H - c * w) * x * y) = F * (E ^ 2 / π ^ 2) *
      ((H - c * w) * (π ^ 2 / E ^ 2 * v * (x * y))) := by
  field_simp
  ring

theorem compare (r : ℝ → ℝ) (ha : ∀ x, (a x).re = r ‖x‖) (hp : HasNonnegativeFourier a)
    {T S R ε E z H c F : ℝ} {G : Source n → Source d}
    (hT : 0 < T) (hR : 0 < R) (hE : 0 < E) (hg : Good T ε G) (hε : ε ≤ 1)
    (hc : 0 ≤ c) (hcH : c ≤ H) (hF : 0 ≤ F)
    (hm : ∀ s : ℝ, R ^ 2 / 2 ≤ s → s ≤ R ^ 2 →
      let lam := 1 + (S ^ 2)⁻¹
      max (r (Real.sqrt s / R)) 0 * Real.exp (π * lam * s) ≤
        F * (H - c * min 1 ((lam ^ 2 * s - z) ^ 2)) * (lam ^ 4 * s ^ 2)) :
    ShellRadial.mass r T S R G ≤
      F * (E ^ 2 / π ^ 2) * (H * total T S R E G - c * defect T S R E z G) := by
  let lam := 1 + (S ^ 2)⁻¹
  let s (ξ : Source n) := ‖ξ‖ ^ 2 / lam ^ 2
  let U := {ξ : Source n | R ^ 2 / 2 ≤ s ξ ∧ s ξ ≤ R ^ 2}
  let A := annulus (n := n) S R
  let b := 𝓕 (fun x => (traceDensity T S G x : ℂ))
  let V := (S ^ 2 / 2) ^ n
  let g := density T S E G
  have hl : 0 < lam := by unfold lam; positivity
  have hs : Measurable s := by unfold s; fun_prop
  have hu : MeasurableSet U := (measurableSet_le measurable_const hs).inter
    (measurableSet_le hs measurable_const)
  have hsub : U ⊆ A := fun ξ hξ =>
    ⟨(by linarith [sq_nonneg R] : R ^ 2 / 3 ≤ R ^ 2 / 2).trans hξ.1,
      hξ.2.trans (by linarith [sq_nonneg R])⟩
  have hi : IntegrableOn g A := ConcentrationDensity.integrable hT hg hε
  have hw := integrable_weight z hi
  have hpos := ShellRadial.integrable r ha hp (S := S) hT hR hg hε
  unfold ShellRadial.mass total defect
  dsimp only
  rw [← integral_const_mul]
  refine integrate (w := weight z) hu hsub hi hw (hpos.integrableOn.const_mul _)
    (by positivity) (fun ξ => mul_nonneg
      (sub_nonneg.mpr ((mul_le_of_le_one_right hc (min_le_left _ _)).trans hcH))
      (density_nonneg _ _ _ _ _)) ?_
  intro ξ hξ
  have hx : lam ^ 2 * s ξ = ‖ξ‖ ^ 2 := mul_div_cancel₀ _ (sq_pos_of_pos hl).ne'
  have hx' : lam ^ 4 * s ξ ^ 2 = ‖ξ‖ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul ‖ξ‖, ← mul_pow, hx]
  have hh : max (r (Real.sqrt (s ξ) / R)) 0 * Real.exp (π * lam * s ξ) ≤
      F * (H - c * min 1 ((lam ^ 2 * s ξ - z) ^ 2)) * (lam ^ 4 * s ξ ^ 2) :=
    hm _ hξ.1 hξ.2
  rw [hx,hx'] at hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg (‖b ξ‖)))
    (by positivity : 0 ≤ V⁻¹)).trans_eq ?_
  exact factors F H (weight z ξ) V⁻¹ c (‖ξ‖ ^ 4) (‖b ξ‖ ^ 2) hE

end
end SedenionicHopf.ConcentrationIntegral
