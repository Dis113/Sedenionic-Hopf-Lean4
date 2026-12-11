import SedenionicHopf.OuterBudget
import SedenionicHopf.OuterProjection
import SedenionicHopf.OuterTreePlancherel

/-!
# Directional projections of the actual logarithmic height
-/

namespace SedenionicHopf.OuterTests

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterHeight OuterLog OuterBudget OuterTree OuterProjection OuterProjectionFourier
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open scoped ComplexConjugate SchwartzMap
open Finset

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {m : ℕ} {R A p N U : ℝ} {f : E → ℂ} {θ : ℕ → E}

def total (m : ℕ) (a : ℕ → L²) (x : E) : ℂ := ∑ i ∈ range (2^m), a i x

def energy (m : ℕ) (a : ℕ → L²) (x : E) : ℝ := Fsq m fun i => a i x

def Ordered (m : ℕ) (θ : ℕ → E) : Prop :=
  ∀ᵐ ξ, OneChange m (fun i => 0 < ⟪ξ, θ i⟫)

def Overlap (m : ℕ) (a : ℕ → L²) (N : ℝ) : Prop :=
  ∀ᵐ ξ, (((range (2 ^ m)).filter fun i => fourier (a i) ξ ≠ 0).card : ℝ) ≤ N

theorem total_mem (m : ℕ) (a : ℕ → L²) : MemLp (total m a) 2 :=
  memLp_finset_sum _ (f := fun i x => a i x) fun _ _ => Lp.memLp _

theorem energies {a : ℕ → L²} (hN : 0 ≤ N) (ho : Overlap m a N)
    (hu : (∑ i ∈ range (2^m), ∫ x, ‖a i x‖^2) ≤ U) :
    Bound volume (fun x => ‖total m a x‖^2) (N * U) ∧
    Bound volume (energy m a) ((m+1:ℝ) * N * U) := by
  have h := integral_sum_le fourier.toLinearIsometry m a ho
  have h' := integral_Fsq_le fourier.toLinearIsometry m a ho
  exact ⟨⟨(total_mem m a).norm.integrable_sq, fun _ => sq_nonneg _,
    h.trans (mul_le_mul_of_nonneg_left hu hN)⟩,
    ⟨integrable_Fsq m a,fun _ => Fsq_nonneg _ _,h'.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))⟩⟩

/-- The representative of the projection can be chosen separately at
each center. Only scalar bounds on the input will be integrated over y. -/
theorem projections (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p)
    (hf : Measurable f) (hi : Integrable (power p A f)) (hθ : ∀ i ∈ range (2^m), θ i ≠ 0)
    (hs : Ordered m θ) (y : E) :
    ∃ g : L², (∀ᵐ x, g x = (H R A f (y,x) : ℂ)) ∧
      (∀ᵐ x, ∀ i ∈ range (2^m), (project (θ i) g x).re = H R A f (y,x) / 2) ∧
      Bound volume (fun x => Ssq m (fun i => project (θ i) g x))
        (m * row (fun t => H R A f t ^ 2) y) := by
  let u : E → ℂ := fun x => (H R A f (y,x) : ℂ)
  have hu : MemLp u 2 := by
    have hm := (OuterLog.measurable R A hf).comp (measurable_const (a := y) |>.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp
      hm).aestronglyMeasurable).mpr
    simpa only [u,Function.comp_def,id_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      using slice hR hA hp hf hi (q := 2) (by decide) y
  let g := hu.toLp u
  have he : ∀ᵐ x, g x = (H R A f (y,x) : ℂ) := hu.coeFn_toLp
  refine ⟨g,he,?_,integrable_Ssq m (fun i => project (θ i) g),fun _ => Ssq_nonneg _ _,?_⟩
  · exact (ae_ball_iff (Finset.countable_toSet _)).mpr
      fun i hi => project_real_ae (hθ i hi) he
  · have hh := integral_Ssq_le fourier.toLinearIsometry m (fun i => project (θ i) g) g
      (fun i ξ => 0 < ⟪ξ, θ i⟫) hs (fun i _ => fourier_project_ae (θ i) g)
    refine hh.trans_eq (congrArg (fun z : ℝ => (m:ℝ) * z) (integral_congr_ae ?_))
    filter_upwards [he] with x hx
    simp [hx]

end
end SedenionicHopf.OuterTests
