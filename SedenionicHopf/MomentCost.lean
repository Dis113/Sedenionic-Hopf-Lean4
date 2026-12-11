import SedenionicHopf.MomentNorm
import SedenionicHopf.MomentTheta

/-!
# Optimal planar Lᵖ errors and a common upper bound

The order of the infimum over centers, the lower limit and the
infimum over entire maps agrees with equation (20.3).
-/

namespace SedenionicHopf.MomentCost

open Filter Metric MeasureTheory EuclideanWirtinger ProjectiveHolomorphic MetricDiscrepancy
  MomentNorm QuadraticPadding
open scoped Topology ENNReal Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {d D : ℕ} {p q : ℝ≥0∞}

def minimal (p : ℝ≥0∞) (f : E → Projectivization ℂ (Source d)) (T : ℝ) :=
  ⨅ z : E, localError p f z T

def cost (p : ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  ⨅ f : {f : E → Projectivization ℂ (Source d) // ∀ x, HasHolomorphicLiftAt f x},
    liminf (minimal p f.val) atTop

theorem competitor {f : E → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasHolomorphicLiftAt f x) (p : ℝ≥0∞) :
    cost p d ≤ liminf (minimal p f) atTop :=
  iInf_le (fun g : {g : E → Projectivization ℂ (Source d) //
    ∀ x, HasHolomorphicLiftAt g x} => liminf (minimal p g.val) atTop) ⟨f,hf⟩

theorem cost_uniform {f : E → Projectivization ℂ (Source d)}
    (hf : ∀ x, HasHolomorphicLiftAt f x) {C : ℝ} (hb : ∀ x, hs f x ≤ C) (p : ℝ≥0∞) :
    cost p d ≤ ENNReal.ofReal C := by
  have ht : Tendsto (fun _ : ℝ => ENNReal.ofReal C) atTop (𝓝 (ENNReal.ofReal C)) :=
    tendsto_const_nhds
  refine (competitor hf p).trans ?_
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (iInf_le _ (0 : E)).trans (uniform hT hb p 0)

theorem finite (p : ℝ≥0∞) (hd : 1 ≤ d) : cost p d ≠ ⊤ := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : Source d)
  let f : E → Projectivization ℂ (Source d) := fun _ => Projectivization.mk ℂ v hv
  have hf (x : E) : HasHolomorphicLiftAt f x :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun _ => v, differentiableOn_const v,
      fun _ _ => hv, fun _ _ => rfl⟩
  have hh (x : E) : hs f x ≤ hs f 0 := by
    have h := Chapter20WindowLift.translate_hs (c := x) (x := 0) (hf (x + 0))
    exact le_of_eq (by simpa only [f,add_zero] using h.symm)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cost_uniform hf hh p)

theorem pad (p : ℝ≥0∞) : Antitone (cost p) := by
  intro d D hd
  obtain ⟨L⟩ := CapacityMonotone.exists_isometry hd
  unfold cost
  refine le_iInf fun f => ?_
  let g := Projectivization.map L.toLinearMap L.injective ∘ f.val
  have hg : ∀ x, HasHolomorphicLiftAt g x := fun x => (hs_isometry L (f.property x)).1
  have he : hs g = hs f.val := funext fun x => (hs_isometry L (f.property x)).2
  refine (competitor hg p).trans_eq ?_
  have h : minimal p g = minimal p f.val := by
    funext T
    simp only [minimal,localError,he]
  rw [h]

theorem monotone (d : ℕ) : Monotone (fun p => cost p d) := by
  intro p q hp
  apply iInf_mono
  intro f
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact iInf_mono (mono hp hT f.property)

theorem quadratic (d : ℕ) : cost 2 d = QuadraticAverage.cost 1 d := by
  unfold cost QuadraticAverage.cost
  apply iInf_congr
  intro f
  apply Filter.liminf_congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  apply iInf_congr
  intro z
  rw [two]
  have hc : Continuous (hs f.val) :=
    continuous_iff_continuousOn_univ.mpr (continuousOn_hs (fun x _ => f.property x))
  exact QuadraticBall.rms_eq_of_integrable hT
    (((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall)

/-- Extend the sequence constantly from dimension one to index zero.
The inverse law minimizes over positive integers only. -/
def error (p : ℝ≥0∞) (d : ℕ) : ℝ := (cost p (max 1 d)).toReal

theorem value (p : ℝ≥0∞) (hd : 1 ≤ d) : error p d = (cost p d).toReal := by
  rw [error,max_eq_right hd]

theorem antitone (p : ℝ≥0∞) : Antitone (error p) :=
  fun _ _ h => ENNReal.toReal_mono (finite p (le_max_left _ _)) (pad p (max_le_max_left _ h))

theorem compare (hp : p ≤ q) (d : ℕ) : error p d ≤ error q d :=
  ENNReal.toReal_mono (finite q (le_max_left _ _)) (monotone _ hp)

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ p : ℝ≥0∞,
    error p d ≤ C * d * Real.exp (-(π / √3) * d) := by
  obtain ⟨C,hC,h⟩ := MomentTheta.upper
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with d hd hd'
  obtain ⟨f,hf,hb⟩ := hd
  intro p
  rw [value p hd']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cost_uniform hf hb p)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end
end SedenionicHopf.MomentCost
