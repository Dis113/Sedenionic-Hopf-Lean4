import SedenionicHopf.SphereRestriction
import SedenionicHopf.SphereIntegral

/-!
# From the weighted projection energy to the original pairing

Localize the frequency test separately for each packet. Use one
window on each side of Cauchy–Schwarz, then sum over the directions.
The center is fixed throughout this argument.
-/

namespace SedenionicHopf.SpherePair

open MeasureTheory Filter EuclideanWirtinger Finset OuterProjectionSupport
  OuterProjection SphereClip
open SphereSupport (correction)
open OuterProduct (small)
open OuterBudget (Bound)
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

def total (s : Finset ι) (a : ι → L²) (x : E) := ∑ i ∈ s, a i x

def term (φ : E → ℝ) (f g : E → ℂ) (x : E) :=
  (φ x ^ 2) • (f x * conj (g x))

def testEnergy (s : Finset ι) (φ : E → ℝ) (u : ι → L²) (x : E) : ℝ :=
  φ x ^ 2 * ∑ i ∈ s, ‖u i x‖^2

def costEnergy (s : Finset ι) (φ : E → ℝ) (a w : ι → L²) (x : E) : ℝ :=
  ∑ i ∈ s, φ x ^ 2 * ‖a i x‖^2 * ‖w i x‖^2

theorem integrable_pair (f b : L²) : Integrable fun x => f x * conj (b x) := by
  simpa only [RCLike.inner_apply',mul_comm] using (L2.integrable_inner (𝕜 := ℂ) b f)

variable {s : Finset ι} {c D T W : ℝ} {φ : Source n → ℝ}
  {a b w : ι → Lp ℂ 2 (volume : Measure (Source n))} {f F : Lp ℂ 2 (volume : Measure (Source n))} {θ : ι → Source n}

private theorem cs (s : Finset ι) (u : ι → L²) (x : E)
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
  rw [norm_mul,RCLike.norm_conj,he i hi,SphereSupport.correction,norm_smul,Real.norm_of_nonneg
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
theorem estimate (ht : Integrable (term φ f (total s a)))
    (hd : (∫ x, ‖term φ f (damp s θ a F) x‖) ≤ T)
    (hp : ∀ᵐ x, ∀ i ∈ s, 0 ≤ (project (θ i) F x).re)
    (he : ∀ i ∈ s, ∃ z : L², (∀ᵐ x, z x = correction φ (a i) (project (θ i) F) x) ∧
      Supported (θ i) c z ∧
      (∫ x, f x * conj (z x)) = ∫ x, SphereSupport.restrict c (θ i) f x * conj (z x))
    (hu : Bound volume (testEnergy s φ (fun i => SphereSupport.restrict c (θ i) f)) D)
    (hv : Bound volume (costEnergy s φ a (fun i => project (θ i) F)) W) :
    ‖∫ x, term φ f (total s a) x‖ ≤ T + 2 * (Real.sqrt D * Real.sqrt W) := by
  choose! b hb _hs hz using he
  let u i := SphereSupport.restrict c (θ i) f
  have he' : ∀ᵐ x, ∀ i ∈ s, b i x = correction φ (a i) (project (θ i) F) x :=
    (ae_ball_iff s.countable_toSet).mpr hb
  have h1 := integrable_finset_sum s (fun i _ => integrable_pair f (b i))
  have h2 := integrable_finset_sum s (fun i _ => integrable_pair (u i) (b i))
  have h3 : (∫ x, ∑ i ∈ s, f x * conj (b i x)) = ∫ x, ∑ i ∈ s, u i x * conj (b i x) := by
    rw [integral_finset_sum s (fun i _ => integrable_pair f (b i)),
      integral_finset_sum s (fun i _ => integrable_pair (u i) (b i))]
    exact sum_congr rfl fun i hi => hz i hi
  have h4 : ‖∫ x, ∑ i ∈ s, f x * conj (b i x)‖ ≤ 2 * (Real.sqrt D * Real.sqrt W) := by
    rw [h3]
    have h := OuterBudget.scale (by norm_num : (0:ℝ) ≤ 2) (OuterBudget.pair hu hv)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae h2.norm h.1 ?_).trans h.2.2)
    filter_upwards [he',hp] with x hx hpx using cs s u x hpx hx
  refine (le_of_eq (congrArg norm (add_sub_cancel_right
    (∫ x, term φ f (total s a) x) (∫ x, ∑ i ∈ s, f x * conj (b i x))).symm)).trans
      ((norm_sub_le _ _).trans (add_le_add ?_ h4))
  rw [← integral_add ht h1]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq
    (integral_congr_ae ?_)) hd)
  filter_upwards [he'] with x hx
  have hsum : ∑ i ∈ s, b i x = φ x ^ 2 • (damp s θ a F x - total s a x) := by
    rw [damp,total,← sum_sub_distrib,Finset.smul_sum]
    exact sum_congr rfl fun i hi => by rw [hx i hi,SphereSupport.correction,mul_sub,mul_one]
  change ‖term φ f (total s a) x + ∑ i ∈ s, f x * conj (b i x)‖ = _
  rw [← Finset.mul_sum,← map_sum,hsum,term]
  simp only [term,Complex.real_smul,map_mul,Complex.conj_ofReal,map_sub]
  congr 1
  ring

end
end SedenionicHopf.SpherePair
