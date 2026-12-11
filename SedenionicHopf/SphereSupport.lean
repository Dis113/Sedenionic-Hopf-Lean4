import SedenionicHopf.SphereLog
import SedenionicHopf.HopfCapChart
import SedenionicHopf.OuterProduct
import SedenionicHopf.OuterProjectionExp

/-!
# Outward support of the correction in Theorem 20.19

The nonnegative logarithmic height produces a projected exponential
whose difference from one has nonnegative directional frequencies.
After both translated windows the test uses only the half-space from
the packet tail estimate, with threshold r - (M+2)/R.
-/

namespace SedenionicHopf.SphereSupport

open MeasureTheory Filter EuclideanWirtinger HopfCapChart OuterProjection
  OuterProjectionSupport OuterProjectionFourier
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterProjection.cut OuterProjection.cut_ae from SedenionicHopf.OuterProjection
open private OuterTree.integral_sq from SedenionicHopf.OuterTreePlancherel

variable {n : ℕ} {θ : Source n}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem product {u v : L²} {s t K : ℝ} (hu : Supported θ s u)
    (hv : Supported θ t v) (hb : ∀ᵐ x, ‖u x‖ ≤ K) :
    ∃ b : L², Supported θ (s+t) b ∧ ∀ᵐ x, b x = u x * v x := by
  have h : MemLp (fun x => u x * v x) 2 := by
    apply (Lp.memLp v).of_le_mul (c := K)
      ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))
    filter_upwards [hb] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨h.toLp _, hu.mul hv h.coeFn_toLp, h.coeFn_toLp⟩

def correction (φ : E → ℝ) (a w : L²) (x : E) : ℂ :=
  (φ x ^ 2 : ℝ) • (a x * (Complex.exp (-2 * w x) - 1))

/-- Each of the two window factors costs at most 1/R in the outward direction. -/
theorem shifted {D : ℕ} {R r M A K : ℝ} {φ : E → ℝ} {f : E → ℂ} {a F : L²} {y : E}
    (hk : ∀ x, ‖φ x‖ ≤ K)
    (hφ : ∃ u : L², (∀ᵐ x, u x = (φ x : ℂ)) ∧ Supported θ (-(1/R)) u)
    (ha : ∀ᵐ ξ, fourier a ξ ≠ 0 → ξ ∈ cap R r M θ) (hθ : ‖θ‖ = 1)
    (hF : ∀ᵐ x, F x = (SphereLog.H D R A f (y,x) : ℂ)) :
    ∃ b : L², (∀ᵐ x, b x = correction φ a (project θ F) x) ∧
      Supported θ (r - (M+2)/R) b := by
  have hs : Supported θ (r-M/R) a := by
    filter_upwards [ha] with ξ hξ ht
    by_contra hn
    linarith only [(abs_le.mp (hξ hn).1).1, ht]
  have hne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  have hw : ∀ᵐ x, 0 ≤ (project θ F x).re := by
    filter_upwards [project_real_ae hne hF] with x hx
    rw [hx]
    exact div_nonneg (SphereHeight.nonneg _ _ _) (by norm_num)
  obtain ⟨d,hd,he⟩ := OuterProjectionExp.exists_exp (supported_project θ F) hw
  have hd' : ∀ᵐ x, ‖d x‖ ≤ 2 := by
    filter_upwards [hw,he] with x hx he'
    rw [he']
    exact OuterProduct.bounded _ hx
  obtain ⟨u,hu,hsu⟩ := hφ
  have hb : ∀ᵐ x, ‖u x‖ ≤ K := by
    filter_upwards [hu] with x hx
    rw [hx, Complex.norm_real]
    exact hk _
  obtain ⟨v,hv,hv'⟩ := product hd hs hd'
  obtain ⟨c,hc,hc'⟩ := product hsu hv hb
  obtain ⟨b,hb',hb''⟩ := product hsu hc hb
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [hu,hv',hc',hb'',he] with x h1 h2 h3 h4 h5
    rw [h4,h3,h2,h1,h5,correction,Complex.real_smul,Complex.ofReal_pow]
    ring
  · convert hb' using 1
    ring

private theorem half (c : ℝ) (θ : E) : MeasurableSet {ξ | c ≤ ⟪ξ,θ⟫} :=
  (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

def restrict (c : ℝ) (θ : E) (f : L²) : L² :=
  fourier.symm (OuterProjection.cut (half c θ) (fourier f))

/-- The restricted test has exactly the energy charged in `hopfpack39`. -/
theorem integral_restrict (c : ℝ) (θ : E) (f : L²) :
    (∫ x, ‖restrict c θ f x‖^2) = ∫ ξ in {ξ | c ≤ ⟪ξ,θ⟫}, ‖fourier f ξ‖^2 := by
  rw [OuterTree.integral_sq,restrict,fourier.symm.norm_map,
    ← OuterTree.integral_sq,← integral_indicator (half c θ)]
  apply integral_congr_ae
  filter_upwards [OuterProjection.cut_ae (half c θ) (fourier f)] with ξ h
  rw [h]
  simp only [Set.indicator]
  split <;> simp

/-- The part of the test below the threshold pairs to zero with the correction. -/
theorem pairing {c : ℝ} {b : L²} (hs : Supported θ c b) (f : L²) :
    (∫ x, f x * conj (b x)) = ∫ x, restrict c θ f x * conj (b x) := by
  have he (u : L²) : (∫ x, u x * conj (b x)) = (inner b u : ℂ) := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply']
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [he,he,restrict,← fourier.inner_map_map b f,← fourier.inner_map_map b (fourier.symm _),
    fourier.apply_symm_apply,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs,OuterProjection.cut_ae (half c θ) (fourier f)] with ξ h h'
  rw [h']
  by_cases hx : c ≤ ⟪ξ,θ⟫
  · simp only [Set.indicator,Set.mem_setOf_eq,if_pos hx]
  · rw [h (lt_of_not_ge hx),inner_zero_left,inner_zero_left]

end
end SedenionicHopf.SphereSupport
