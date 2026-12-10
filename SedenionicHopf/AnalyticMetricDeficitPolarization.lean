import SedenionicHopf.AnalyticMetricDeficitBasic
import SedenionicHopf.HolomorphicPolarization

/-!
# Bounded holomorphic polarization of the actual metric Gram formula

Reflection in the first Hilbert argument turns its conjugate linearity
into complex analyticity. All estimates use Hilbert norms and
Cauchy--Schwarz, so no target-coordinate count enters the constants.
-/

namespace SedenionicHopf.AnalyticMetricDeficit

open Set Metric Complex
open scoped Topology ComplexConjugate BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The actual reflected Hilbert pairing along a complex line. -/
def polarizedInner (U V : ℂ → E) (t : ℂ) : ℂ :=
  @inner ℂ E _ (U (conj t)) (V t)

/-- Holomorphic polarization of the actual directional Gram quotient. -/
def polarizedMetric (F D : ℂ → E) (t : ℂ) : ℂ :=
  (polarizedInner D D t * polarizedInner F F t -
    polarizedInner F D t * polarizedInner D F t) /
      ((Real.pi : ℂ) * polarizedInner F F t ^ 2)

/-- On the real line the polarized expression is exactly the original
real Gram quotient, embedded in the complex numbers. -/
theorem polarizedMetric_real (F D : ℂ → E) (t : ℝ) :
    polarizedMetric F D (t : ℂ) =
      (((‖D (t : ℂ)‖ ^ 2 * ‖F (t : ℂ)‖ ^ 2 -
        ‖@inner ℂ E _ (F (t : ℂ)) (D (t : ℂ))‖ ^ 2) /
        (Real.pi * ‖F (t : ℂ)‖ ^ 4) : ℝ) : ℂ) := by
  simp only [polarizedMetric, polarizedInner, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  rw [← inner_conj_symm (D (t : ℂ)) (F (t : ℂ)), Complex.mul_conj']
  change (((‖D (t : ℂ)‖ : ℂ) ^ 2 * (‖F (t : ℂ)‖ : ℂ) ^ 2 -
    (‖@inner ℂ E _ (F (t : ℂ)) (D (t : ℂ))‖ : ℂ) ^ 2) /
    ((Real.pi : ℂ) * ((‖F (t : ℂ)‖ : ℂ) ^ 2) ^ 2)) = _
  push_cast
  ring

/-- In a normalized affine chart the polarized denominator stays
uniformly away from zero. -/
theorem norm_polarizedInner_affine_lower (e : E) (g : ℂ → E) (t : ℂ)
    (he : ‖e‖ = 1)
    (horth : @inner ℂ E _ e (g t) = 0)
    (horth' : @inner ℂ E _ e (g (conj t)) = 0)
    (hg : ‖g t‖ ≤ (1 : ℝ) / 2) (hg' : ‖g (conj t)‖ ≤ (1 : ℝ) / 2) :
    (3 : ℝ) / 4 ≤ ‖polarizedInner (fun z => e + g z) (fun z => e + g z) t‖ := by
  have horth'' : @inner ℂ E _ (g (conj t)) e = 0 := inner_eq_zero_symm.mp horth'
  have hsum : polarizedInner (fun z => e + g z) (fun z => e + g z) t =
      1 + @inner ℂ E _ (g (conj t)) (g t) := by
    simp [polarizedInner, inner_add_left, inner_add_right, horth, horth'',
      inner_self_eq_norm_sq_to_K, he]
  have hi : ‖@inner ℂ E _ (g (conj t)) (g t)‖ ≤ (1 : ℝ) / 4 := by
    calc
      _ ≤ ‖g (conj t)‖ * ‖g t‖ := norm_inner_le_norm _ _
      _ ≤ (1 / 2) * (1 / 2) := by gcongr
      _ = (1 : ℝ) / 4 := by norm_num
  rw [hsum]
  have htri := norm_sub_norm_le (1 : ℂ) (-@inner ℂ E _ (g (conj t)) (g t))
  simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
  linarith

/-- A dimension-independent bound for the actual polarized rational
Gram expression. -/
theorem norm_polarizedMetric_le (F D : ℂ → E) (t : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ‖F t‖ ≤ (3 : ℝ) / 2) (hF' : ‖F (conj t)‖ ≤ (3 : ℝ) / 2)
    (hD : ‖D t‖ ≤ B) (hD' : ‖D (conj t)‖ ≤ B)
    (hden : (3 : ℝ) / 4 ≤ ‖polarizedInner F F t‖) :
    ‖polarizedMetric F D t‖ ≤ 8 * B ^ 2 / Real.pi := by
  have hff : ‖polarizedInner F F t‖ ≤ (9 : ℝ) / 4 := by
    calc
      _ ≤ ‖F (conj t)‖ * ‖F t‖ := norm_inner_le_norm _ _
      _ ≤ (3 / 2) * (3 / 2) := by gcongr
      _ = (9 : ℝ) / 4 := by norm_num
  have hdd : ‖polarizedInner D D t‖ ≤ B ^ 2 := by
    calc
      _ ≤ ‖D (conj t)‖ * ‖D t‖ := norm_inner_le_norm _ _
      _ ≤ B * B := by gcongr
      _ = B ^ 2 := by ring
  have hfd : ‖polarizedInner F D t‖ ≤ (3 / 2) * B := by
    exact (norm_inner_le_norm (F (conj t)) (D t)).trans (by gcongr)
  have hdf : ‖polarizedInner D F t‖ ≤ B * (3 / 2) := by
    exact (norm_inner_le_norm (D (conj t)) (F t)).trans (by gcongr)
  have hnum : ‖polarizedInner D D t * polarizedInner F F t -
      polarizedInner F D t * polarizedInner D F t‖ ≤ (9 / 2) * B ^ 2 := by
    calc
      _ ≤ ‖polarizedInner D D t * polarizedInner F F t‖ +
          ‖polarizedInner F D t * polarizedInner D F t‖ := norm_sub_le _ _
      _ ≤ B ^ 2 * (9 / 4) + ((3 / 2) * B) * (B * (3 / 2)) := by
        simp only [norm_mul]
        gcongr
      _ = (9 / 2) * B ^ 2 := by ring
  have hdenpos : 0 < ‖polarizedInner F F t‖ := by linarith
  calc
    ‖polarizedMetric F D t‖ =
        ‖polarizedInner D D t * polarizedInner F F t -
          polarizedInner F D t * polarizedInner D F t‖ /
          (Real.pi * ‖polarizedInner F F t‖ ^ 2) := by
      simp [polarizedMetric, norm_div, norm_mul, norm_pow,
        Complex.norm_real, abs_of_pos Real.pi_pos]
    _ ≤ ((9 / 2) * B ^ 2) / (Real.pi * ((3 : ℝ) / 4) ^ 2) := by gcongr
    _ = 8 * B ^ 2 / Real.pi := by ring

/-- The reflected Hilbert pairing of finite-dimensional holomorphic
vector fields is holomorphic, proved coordinatewise from actual complex
differentiability and scalar reflection. -/
theorem differentiableOn_polarizedInner {d : ℕ}
    {U V : ℂ → EuclideanSpace ℂ (Fin d)} {R : ℝ}
    (hU : DifferentiableOn ℂ U (ball 0 R)) (hV : DifferentiableOn ℂ V (ball 0 R)) :
    DifferentiableOn ℂ (polarizedInner U V) (ball 0 R) := by
  have hcoordU (j : Fin d) : DifferentiableOn ℂ (fun z => U z j) (ball 0 R) :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).differentiable.comp_differentiableOn hU
  have hcoordV (j : Fin d) : DifferentiableOn ℂ (fun z => V z j) (ball 0 R) :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).differentiable.comp_differentiableOn hV
  have hsum : DifferentiableOn ℂ
      (fun z => ∑ j : Fin d, V z j * conj (U (conj z) j)) (ball 0 R) := by
    apply DifferentiableOn.sum
    intro j _
    exact (hcoordV j).mul
      (HolomorphicPolarization.differentiableOn_conj_reflection (hcoordU j))
  simpa only [polarizedInner, PiLp.inner_apply, RCLike.inner_apply] using hsum

/-- The polarized rational Gram expression is holomorphic wherever its
actual polarized denominator is nonzero. -/
theorem differentiableOn_polarizedMetric {d : ℕ}
    {F D : ℂ → EuclideanSpace ℂ (Fin d)} {R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R)) (hD : DifferentiableOn ℂ D (ball 0 R))
    (h0 : ∀ t ∈ ball (0 : ℂ) R, polarizedInner F F t ≠ 0) :
    DifferentiableOn ℂ (polarizedMetric F D) (ball 0 R) := by
  have hff := differentiableOn_polarizedInner hF hF
  have hdd := differentiableOn_polarizedInner hD hD
  have hfd := differentiableOn_polarizedInner hF hD
  have hdf := differentiableOn_polarizedInner hD hF
  exact ((hdd.mul hff).sub (hfd.mul hdf)).div ((hff.pow 2).const_mul (Real.pi : ℂ))
    (fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (pow_ne_zero 2 (h0 t ht)))

end

end SedenionicHopf.AnalyticMetricDeficit
