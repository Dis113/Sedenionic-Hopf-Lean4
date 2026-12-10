import SedenionicHopf.HolomorphicPolarization
import SedenionicHopf.ProjectiveProjector
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polarization of a Gaussian log-norm estimate

Reflection in the parameter makes the Hermitian pairing holomorphic along the
line. The diagonal estimate controls the real axis. Away from the real axis
the distance between the two arguments determines the exponential growth.
-/

namespace SedenionicHopf.GrowingPolarization

open Set Metric ProjectiveProjector
open scoped ComplexConjugate

noncomputable section

variable {n d : ℕ} {R δ : ℝ}

private theorem differentiableAt_pair {U : ℂ → EuclideanSpace ℂ (Fin n)} {t : ℂ}
    (h : DifferentiableAt ℂ U t) (h' : DifferentiableAt ℂ U (conj t)) :
    DifferentiableAt ℂ (fun z => @inner ℂ _ _ (U (conj z)) (U z)) t := by
  have hc (j : Fin n) : DifferentiableAt ℂ (fun z => U z j) t :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiableAt.comp t h
  have hc' (j : Fin n) : DifferentiableAt ℂ (fun z => U z j) (conj t) :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiableAt.comp _ h'
  have hs : DifferentiableAt ℂ
      (fun z => ∑ j : Fin n, U z j * conj (U (conj z) j)) t := by
    apply DifferentiableAt.sum
    intro j _
    exact (hc j).mul
      (HolomorphicPolarization.hasDerivAt_conj_reflection (hc' j).hasDerivAt).differentiableAt
  simpa only [PiLp.inner_apply, RCLike.inner_apply] using hs

/-- The reflected Gaussian error in the complex parameter of the line. -/
def error (G : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d))
    (γ : ℂ → EuclideanSpace ℂ (Fin n)) (t : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * @inner ℂ _ _ (γ (conj t)) (γ t)) *
    @inner ℂ _ _ (G (γ (conj t))) (G (γ t)) - 1

variable {G : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin d)}
  {γ : ℂ → EuclideanSpace ℂ (Fin n)} {t : ℂ}

/-- It suffices that both reflected arguments stay in the domain. -/
theorem differentiableOn_error {s : Set ℂ} (hG : DifferentiableOn ℂ G (ball 0 R))
    (hγ : Differentiable ℂ γ) (hx : ∀ t ∈ s, γ t ∈ ball 0 R)
    (hy : ∀ t ∈ s, γ (conj t) ∈ ball 0 R) :
    DifferentiableOn ℂ (error G γ) s := by
  intro t ht
  have hp := differentiableAt_pair (hγ t) (hγ (conj t))
  have hg : DifferentiableAt ℂ (G ∘ γ) t :=
    (hG.differentiableAt (isOpen_ball.mem_nhds (hx t ht))).comp t (hγ t)
  have hg' : DifferentiableAt ℂ (G ∘ γ) (conj t) :=
    (hG.differentiableAt (isOpen_ball.mem_nhds (hy t ht))).comp _ (hγ _)
  exact (((hp.const_mul (-(Real.pi : ℂ))).cexp.mul
    (differentiableAt_pair hg hg')).sub_const 1).differentiableWithinAt

/-- On the real axis the complex error is the exponential of the real
logarithmic defect, minus one. -/
theorem error_base (h0 : ∀ x ∈ ball 0 R, G x ≠ 0)
    (hlog : ∀ x ∈ ball 0 R, |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤ δ)
    (hδ : δ ≤ 1) (hx : γ t ∈ ball 0 R) (ht : t.im = 0) :
    ‖error G γ t‖ ≤ Real.exp 1 * δ := by
  have hp := norm_pos_iff.mpr (h0 _ hx)
  have hd := hlog _ hx
  have he : error G γ t =
      ((Real.exp (Real.log (‖G (γ t)‖ ^ 2) - Real.pi * ‖γ t‖ ^ 2) - 1 : ℝ) : ℂ) := by
    rw [error, Complex.conj_eq_iff_im.mpr ht, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, sub_eq_add_neg (Real.log _), Real.exp_add,
      Real.exp_log (pow_pos hp 2), mul_comm (‖G (γ t)‖ ^ 2)]
    push_cast
    rw [neg_mul]
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_le (hd.trans hδ)).trans
    (mul_le_mul (by linarith [Real.add_one_le_exp (1 : ℝ)]) hd (abs_nonneg _)
      (Real.exp_pos _).le)

private theorem kernel_bounds (h0 : ∀ x ∈ ball 0 R, G x ≠ 0)
    (hlog : ∀ x ∈ ball 0 R, |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤ δ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : x ∈ ball 0 R) (hy : y ∈ ball 0 R) :
    let K := ‖Complex.exp (-(Real.pi : ℂ) * @inner ℂ _ _ y x)‖ * (‖G y‖ * ‖G x‖)
    Real.exp (-δ + Real.pi * ‖x - y‖ ^ 2 / 2) ≤ K ∧
    K ≤ Real.exp (δ + Real.pi * ‖x - y‖ ^ 2 / 2) := by
  have hdx := abs_le.mp (hlog _ hx)
  have hdy := abs_le.mp (hlog _ hy)
  rw [Real.log_pow, Nat.cast_ofNat] at hdx hdy
  have hsq : ‖x - y‖ ^ 2 = ‖y‖ ^ 2 - 2 * (@inner ℂ _ _ y x).re + ‖x‖ ^ 2 := by
    rw [norm_sub_rev]
    exact norm_sub_sq (𝕜 := ℂ) y x
  have hex : ‖Complex.exp (-(Real.pi : ℂ) * @inner ℂ _ _ y x)‖ * (‖G y‖ * ‖G x‖) =
      Real.exp (-Real.pi * (@inner ℂ _ _ y x).re + (Real.log ‖G y‖ + Real.log ‖G x‖)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (h0 _ hx)),
      Real.exp_log (norm_pos_iff.mpr (h0 _ hy)), Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  dsimp only
  rw [hex, hsq, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

/-- Growth away from the real axis only involves the separation of the arguments. -/
theorem error_le (h0 : ∀ x ∈ ball 0 R, G x ≠ 0)
    (hlog : ∀ x ∈ ball 0 R, |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤ δ)
    (hδ : δ ≤ 1) (hx : γ t ∈ ball 0 R) (hy : γ (conj t) ∈ ball 0 R) :
    ‖error G γ t‖ ≤ (Real.exp 1 + 1) * Real.exp (Real.pi * ‖γ t - γ (conj t)‖ ^ 2 / 2) := by
  have hub := (kernel_bounds h0 hlog hx hy).2
  rw [Real.exp_add] at hub
  unfold error
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one, add_mul, one_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans
      (hub.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ) (Real.exp_pos _).le))
  · exact Real.one_le_exp (by positivity)

/-- Dividing out the two lengths restores the Gaussian decay. -/
theorem normalized_inner_le (h0 : ∀ x ∈ ball 0 R, G x ≠ 0)
    (hlog : ∀ x ∈ ball 0 R, |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤ δ)
    (hx : γ t ∈ ball 0 R) (hy : γ (conj t) ∈ ball 0 R) :
    ‖@inner ℂ _ _ (G (γ (conj t))) (G (γ t))‖ / (‖G (γ (conj t))‖ * ‖G (γ t)‖) ≤
      Real.exp δ * Real.exp (-Real.pi * ‖γ t - γ (conj t)‖ ^ 2 / 2) *
        (1 + ‖error G γ t‖) := by
  let a := Complex.exp (-(Real.pi : ℂ) * @inner ℂ _ _ (γ (conj t)) (γ t))
  let b := @inner ℂ _ _ (G (γ (conj t))) (G (γ t))
  let m := ‖G (γ (conj t))‖ * ‖G (γ t)‖
  let D := Real.exp δ * Real.exp (-Real.pi * ‖γ t - γ (conj t)‖ ^ 2 / 2)
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hm : 0 < m := mul_pos (norm_pos_iff.mpr (h0 _ hy)) (norm_pos_iff.mpr (h0 _ hx))
  have hl : 1 ≤ D * (‖a‖ * m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_bounds h0 hlog hx hy).1 hD)
    dsimp only [D]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have he : ‖a‖ * ‖b‖ ≤ 1 + ‖error G γ t‖ := by
    rw [← norm_mul]
    have ht := norm_add_le (a * b - 1) 1
    rw [sub_add_cancel, norm_one, add_comm] at ht
    exact ht
  apply (div_le_iff₀ hm).mpr
  calc
    ‖b‖ ≤ D * (‖a‖ * m) * ‖b‖ := le_mul_of_one_le_left (norm_nonneg _) hl
    _ = D * (‖a‖ * ‖b‖) * m := by ring
    _ ≤ D * (1 + ‖error G γ t‖) * m := by gcongr

/-- The square root of the actual projector overlap is the absolute
normalized Hermitian pairing. -/
theorem sqrt_trace_eq (u v : EuclideanSpace ℂ (Fin d)) :
    Real.sqrt (Matrix.trace (projector u * projector v)).re =
      ‖@inner ℂ _ _ v u‖ / (‖v‖ * ‖u‖) := by
  have he : hermitianProduct v u = @inner ℂ _ _ v u := by
    simp [hermitianProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hn (w : EuclideanSpace ℂ (Fin d)) : normSq w = ‖w‖ ^ 2 :=
    normSq_eq_euclidean_norm_sq w
  rw [Matrix.trace_mul_comm, re_trace_projector_mul, he, hn, hn,
    Complex.normSq_eq_norm_sq, ← mul_pow, ← div_pow, Real.sqrt_sq (by positivity)]

/-- The projector quantity used in the Fourier comparison, at a reflected pair. -/
theorem sqrt_trace_le (h0 : ∀ x ∈ ball 0 R, G x ≠ 0)
    (hlog : ∀ x ∈ ball 0 R, |Real.log (‖G x‖ ^ 2) - Real.pi * ‖x‖ ^ 2| ≤ δ)
    (hx : γ t ∈ ball 0 R) (hy : γ (conj t) ∈ ball 0 R) :
    Real.sqrt (Matrix.trace (projector (G (γ t)) * projector (G (γ (conj t))))).re ≤
      Real.exp δ * Real.exp (-Real.pi * ‖γ t - γ (conj t)‖ ^ 2 / 2) *
        (1 + ‖error G γ t‖) := by
  rw [sqrt_trace_eq]
  exact normalized_inner_le h0 hlog hx hy

end
end SedenionicHopf.GrowingPolarization
