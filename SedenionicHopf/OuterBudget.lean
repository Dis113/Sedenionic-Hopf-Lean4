import SedenionicHopf.OuterCauchy
import SedenionicHopf.OuterLog

/-!
# Averaging the root, dyadic and correction energies
-/

namespace SedenionicHopf.OuterBudget

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  OuterWindow OuterLog
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- A nonnegative integrable quantity of controlled total mass. -/
def Bound {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) (C : ℝ) : Prop :=
  Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂μ) ≤ C

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g h : X → ℝ} {C D R A p : ℝ}

theorem add (hg : Bound μ g C) (hh : Bound μ h D) :
    Bound μ (fun x => g x + h x) (C + D) :=
  ⟨hg.1.add hh.1, fun x => add_nonneg (hg.2.1 _) (hh.2.1 _),
    by rw [integral_add hg.1 hh.1]; exact add_le_add hg.2.2 hh.2.2⟩

theorem scale (hc : 0 ≤ C) (hh : Bound μ h D) :
    Bound μ (fun x => C * h x) (C * D) :=
  ⟨hh.1.const_mul _, fun x => mul_nonneg hc (hh.2.1 _),
    by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hh.2.2 hc⟩

theorem pair (hg : Bound μ g C) (hh : Bound μ h D) :
    Bound μ (fun x => Real.sqrt (g x) * Real.sqrt (h x)) (Real.sqrt C * Real.sqrt D) := by
  obtain ⟨hi,hl⟩ := OuterCauchy.pair hg.1 hh.1 hg.2.1 hh.2.1
  exact ⟨hi, fun x => by positivity, hl.trans (mul_le_mul (Real.sqrt_le_sqrt hg.2.2)
    (Real.sqrt_le_sqrt hh.2.2) (by positivity) (by positivity))⟩

def row (W : Source 1 × Source 1 → ℝ) (y : Source 1) := ∫ x, W (y,x)

theorem average {W : Source 1 × Source 1 → ℝ} (hw : Bound (plane R) W C) :
    Bound (gamma R) (row W) C := by
  refine ⟨hw.1.integral_prod_left,fun _ => integral_nonneg fun _ => hw.2.1 _,?_⟩
  unfold row
  rw [← integral_prod _ hw.1]
  exact hw.2.2

def localize (R : ℝ) (u : Source 1 → ℝ) (t : Source 1 × Source 1) :=
  (bracket R t.1 t.2 ^ 4)⁻¹ * u t.2

theorem local_bound (hR : 0 < R) {u : Source 1 → ℝ} (hu : Bound volume u C) :
    Bound (plane R) (localize R u) (mass * C) := by
  obtain ⟨hi,he⟩ := weighted hR hu.1
  exact ⟨hi,fun t => mul_nonneg (inv_nonneg.mpr (pow_nonneg
    (zero_le_one.trans (one hR _ _)) _)) (hu.2.1 _),he.trans_le
      (mul_le_mul_of_nonneg_left hu.2.2 mass_nonneg)⟩

theorem window (hR : 0 < R) {u χ : Source 1 → ℝ} (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (hu : Bound volume u C) :
    Bound (plane R) (fun t => χ (scaled R t.1 t.2) ^ 2 * u t.2) C := by
  obtain ⟨ht,he⟩ := product hR hi hu.1
  rw [hn,one_mul] at he
  exact ⟨ht,fun t => mul_nonneg (sq_nonneg _) (hu.2.1 _), he.trans_le hu.2.2⟩

variable {f : Source 1 → ℂ}

theorem square (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p)
    (hf : Measurable f) (hi : Bound volume (power p A f) D) :
    Bound (plane R) (fun t => H R A f t ^ 2) (2 * (mass * D)) := by
  obtain ⟨ht,he⟩ := hy34 hR hA hp hf hi.1 (k := 0) (q := 2) (by decide) (by decide)
  simp only [pow_zero,one_mul] at ht he
  norm_num [Nat.factorial] at he
  exact ⟨ht,fun _ => sq_nonneg _,he.trans (by gcongr; exact mass_nonneg; exact hi.2.2)⟩

def weighted_log (R A : ℝ) (f : Source 1 → ℂ) (B : Source 1 → ℝ)
    (t : Source 1 × Source 1) := bracket R t.1 t.2 ^ 12 * B t.2 * H R A f t ^ 2

/-- The two weights in Cauchy–Schwarz have exponents -4 and 28
after squaring. Their geometric mean is precisely the line loss. -/
theorem correction (hR : 0 < R) (hA : 0 < A) (hp : 1 ≤ p)
    (hf : Measurable f) (hi : Bound volume (power p A f) D)
    {B : Source 1 → ℝ} (hn : ∀ x, 0 ≤ B x)
    (hb : Bound volume (fun x => B x ^ 2) C) :
    Bound (plane R) (weighted_log R A f B)
      (Real.sqrt (mass * C) * Real.sqrt (24 * (mass * D))) := by
  obtain ⟨ht,he⟩ := hy34 hR hA hp hf hi.1 (k := 28) (q := 4) (by decide) (by decide)
  norm_num [Nat.factorial] at he
  have hd : Bound (plane R) (fun t => bracket R t.1 t.2 ^ 28 * H R A f t ^ 4)
      (24 * (mass * D)) :=
    ⟨ht,fun _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one hR _ _)) _)
      (by positivity),he.trans (by gcongr; exact mass_nonneg; exact hi.2.2)⟩
  convert pair (local_bound hR hb) hd using 1
  funext t
  have h : 0 < bracket R t.1 t.2 := zero_lt_one.trans_le (one hR _ _)
  have h' := hn t.2
  unfold weighted_log localize
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq (show
    0 ≤ bracket R t.1 t.2 ^ 12 * B t.2 * H R A f t ^ 2 by positivity)]
  congr 1
  field_simp
  ring

end
end SedenionicHopf.OuterBudget
