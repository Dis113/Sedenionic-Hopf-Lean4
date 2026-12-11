import SedenionicHopf.OuterProduct
import SedenionicHopf.OuterClipped

/-!
# Pairing a sector with the restricted test
-/

namespace SedenionicHopf.OuterPair

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterProduct OuterTests OuterClip OuterTail OuterProjectionSupport
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def term (φ : E → ℝ) (f g : E → ℂ) (x : E) :=
  (φ x ^ 2) • (f x * conj (g x))

def testEnergy (s : Finset ℕ) (φ : E → ℝ) (u : ℕ → L²) (x : E) : ℝ :=
  φ x ^ 2 * ∑ i ∈ s, ‖u i x‖^2

def costEnergy (s : Finset ℕ) (φ : E → ℝ) (a w : ℕ → L²) (x : E) : ℝ :=
  ∑ i ∈ s, φ x ^ 2 * ‖a i x‖^2 * ‖w i x‖^2

theorem integrable_pair (f b : L²) : Integrable fun x => f x * conj (b x) := by
  simpa only [RCLike.inner_apply',mul_comm] using (L2.integrable_inner (𝕜 := ℂ) b f)

variable {m : ℕ} {R r M D T W : ℝ} {φ : E → ℝ}
  {a b w u : ℕ → L²} {f : L²} {θ : ℕ → E}

private theorem cs (s : Finset ℕ) (u : ℕ → L²) (x : E)
    (hp : ∀ i ∈ s, 0 ≤ (w i x).re) (he : ∀ i ∈ s, b i x = correction φ (a i) (w i) x) :
    ‖∑ i ∈ s, u i x * conj (b i x)‖ ≤
      2 * (Real.sqrt (testEnergy s φ u x) * Real.sqrt (costEnergy s φ a w x)) := by
  let U i := φ x ^ 2 * ‖u i x‖^2
  let V i := φ x ^ 2 * ‖a i x‖^2 * ‖w i x‖^2
  have hU (i) : 0 ≤ U i := by unfold U; positivity
  have hV (i) : 0 ≤ V i := by unfold V; positivity
  unfold testEnergy costEnergy
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_sqrt_mul_sqrt_le s hU hV) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,RCLike.norm_conj,he i hi,OuterProduct.correction,norm_smul,Real.norm_of_nonneg
    (sq_nonneg _),norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (small _ (hp i hi)) (norm_nonneg _)) (sq_nonneg _))
    (norm_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity),show _ * _ =
    (φ x ^ 2 * ‖u i x‖ * ‖a i x‖ * ‖w i x‖)^2 from
      (show φ x ^ 2 * ‖u i x‖^2 * (φ x ^ 2 * ‖a i x‖^2 * ‖w i x‖^2) = _ by ring),
    Real.sqrt_sq (by positivity)]
  ring

/-- The test can be restricted separately for each packet. All integrals
are handled before averaging over the window centers. -/
theorem estimate (ht : Integrable (term φ f (total m a)))
    (hd : Bound volume (fun x => φ x ^ 2 * ‖f x‖ * ‖damp m a w x‖) T)
    (hp : ∀ᵐ x, ∀ i ∈ range (2^m), 0 ≤ (w i x).re)
    (he : ∀ i ∈ range (2^m), ∃ z : L², (∀ᵐ x, z x = correction φ (a i) (w i) x) ∧
      Supported (θ i) (r - (M+2)/R) z ∧ (a i = 0 → z = 0))
    (hu : Bound volume (testEnergy (range (2^m)) φ
      (fun i => OuterTail.restrict R r M f (a i) (θ i))) D)
    (hv : Bound volume (costEnergy (range (2^m)) φ a w) W) :
    ‖∫ x, term φ f (total m a) x‖ ≤ T + 2 * (Real.sqrt D * Real.sqrt W) := by
  choose! b hb hs hz using he
  let s := range (2^m)
  let u i := OuterTail.restrict R r M f (a i) (θ i)
  have he' : ∀ᵐ x, ∀ i ∈ s, b i x = correction φ (a i) (w i) x :=
    (ae_ball_iff s.countable_toSet).mpr hb
  have h1 := integrable_finset_sum s (fun i _ => integrable_pair f (b i))
  have h2 := integrable_finset_sum s (fun i _ => integrable_pair (u i) (b i))
  have h3 : (∫ x, ∑ i ∈ s, f x * conj (b i x)) = ∫ x, ∑ i ∈ s, u i x * conj (b i x) := by
    rw [integral_finset_sum s (fun i _ => integrable_pair f (b i)),
      integral_finset_sum s (fun i _ => integrable_pair (u i) (b i))]
    exact sum_congr rfl fun i hi => OuterTail.pairing (hs i hi) (hz i hi)
  have h4 : ‖∫ x, ∑ i ∈ s, f x * conj (b i x)‖ ≤ 2 * (Real.sqrt D * Real.sqrt W) := by
    rw [h3]
    have h := scale (by norm_num : (0:ℝ) ≤ 2) (OuterBudget.pair hu hv)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae h2.norm h.1 ?_).trans h.2.2)
    filter_upwards [he',hp] with x hx hpx using cs s u x hpx hx
  refine (le_of_eq (congrArg norm (add_sub_cancel_right
    (∫ x, term φ f (total m a) x) (∫ x, ∑ i ∈ s, f x * conj (b i x))).symm)).trans
      ((norm_sub_le _ _).trans (add_le_add ?_ h4))
  rw [← integral_add ht h1]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq
    (integral_congr_ae ?_)) hd.2.2)
  filter_upwards [he'] with x hx
  have hsum : ∑ i ∈ s, b i x = φ x ^ 2 • (damp m a w x - total m a x) := by
    rw [damp,total,← sum_sub_distrib,Finset.smul_sum]
    exact sum_congr rfl fun i hi => by rw [hx i hi,OuterProduct.correction,mul_sub,mul_one]
  change ‖term φ f (total m a) x + ∑ i ∈ s, f x * conj (b i x)‖ = _
  rw [← Finset.mul_sum,← map_sum,hsum,term]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,map_sub]
  rw [show _ + _ = (↑(φ x ^ 2) : ℂ) * (f x * conj (damp m a w x)) by ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),RCLike.norm_conj,
    mul_assoc]

end
end SedenionicHopf.OuterPair
