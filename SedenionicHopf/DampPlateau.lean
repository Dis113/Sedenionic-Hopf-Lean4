import SedenionicHopf.Chapter20Packet
import SedenionicHopf.Chapter20DampedTest
import SedenionicHopf.Chapter20GlobalMass

/-!
# Identifying the centered test on an entire cap
-/

namespace SedenionicHopf.DampPlateau

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet OuterProjectionFourier OuterTail GaussianWindowNorms BargmannLinearization
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The physical normalization for one band. -/
def factor (R r l : ℝ) := Real.exp (π*r^2/(2*l)) / R^2

def main (r l : ℝ) (m : E → ℝ) (ξ : E) : ℂ :=
  (m ξ : ℂ) * Real.exp (π*(r^2-‖ξ‖^2)/(2*l))

def error (S r l : ℝ) (m : E → ℝ) (ξ : E) : ℂ :=
  (m ξ : ℂ) * Real.exp (π*r^2/(2*l)) * 𝓕 (fun x : E => (W S x : ℂ)) ξ

variable {M R r l j S : ℝ} {θ ξ : E}

theorem radius (hl : 1 ≤ l) (hu : l ≤ 1.01) (hR : 0 < R)
    (hj : 0 ≤ j) (hj' : j ≤ R^2/2) :
    0.7*R ≤ l*Real.sqrt (R^2-j) ∧ l*Real.sqrt (R^2-j) ≤ 1.01*R := by
  have hn : 0 ≤ R^2-j := by linarith
  have he := Real.sq_sqrt hn
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left (Real.sqrt_nonneg _) hl)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith
  · exact mul_le_mul hu (le_of_sq_le_sq (by linarith) hR.le) (Real.sqrt_nonneg _) (by norm_num)

/-- The cutoff in the physical L¹ witness is exactly one, including
the transverse edges of the rescaled packet. -/
theorem plateau (hM : 0 ≤ M) (hR : 100*(M+1) ≤ R)
    (hr : 0.7*R ≤ r) (hu : r ≤ 1.01*R) (hθ : ‖θ‖ = 1) (hξ : ξ ∈ cap R r M θ) :
    1 ≤ ‖ξ‖ ∧ R/2 ≤ ‖ξ‖ ∧ MeanMultiplier.band (R⁻¹ • ξ) = 1 := by
  have h : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le h
  have h0 : 0 ≤ r := by linarith
  have hx := (PacketPairGeometry.cap_bounds hM h h0 (by linarith : r ≤ 2*R) hθ hξ).1
  have ht := (abs_norm_sub_norm_le ξ (r • θ)).trans hx
  rw [norm_smul,Real.norm_of_nonneg h0,hθ,mul_one,abs_le] at ht
  refine ⟨by linarith,by linarith,?_⟩
  have hnorm : ‖R⁻¹ • ξ‖ = ‖ξ‖ / R := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_eq_div]
  rw [MeanMultiplier.band,MeanCutoff.plateau
    (by rw [hnorm,le_div_iff₀ hp]; linarith)
    (by rw [hnorm,div_le_iff₀ hp]; linarith),Complex.ofReal_one]

/-- Pointwise splitting into the packet from Lemma 20.16 and the
Fourier transform of the subtracted Gaussian. -/
theorem split {d : ℕ} {G : E → Source d} {T : ℝ}
    (hM : 0 ≤ M) (hR : 100*(M+1) ≤ R) (hr : 0.7*R ≤ r) (hu : r ≤ 1.01*R)
    (hθ : ‖θ‖ = 1) {m : E → ℝ} (hm : ∀ ξ, m ξ ≠ 0 → ξ ∈ cap R r M θ)
    (S : ℝ) (ξ : E) :
    let l := 1 + (S^2)⁻¹
    (m ξ : ℂ) * (factor R r l * MeanRemainder.spectrum T S R G ξ) =
      main r l m ξ * deconvolved l (field T G) ξ - error S r l m ξ := by
  intro l
  by_cases hz : m ξ = 0
  · simp only [hz,Complex.ofReal_zero,zero_mul,main,error,sub_zero]
  have hp : 0 < R := by linarith
  have hb := (plateau hM hR hr hu hθ (hm ξ hz)).2.2
  have he : Real.exp (π*(r^2-‖ξ‖^2)/(2*l)) * Real.exp (π*‖ξ‖^2/(2*l)) =
      Real.exp (π*r^2/(2*l)) := by rw [← Real.exp_add]; congr 1; ring
  rw [MeanRemainder.spectrum,hb,one_mul,traceDensity,main,error,deconvolved,
    factor,Complex.ofReal_div,← he]
  rw [Complex.ofReal_mul]
  have hn : (↑(R^2) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hp.ne')
  rw [← mul_assoc (_ / _ : ℂ), div_mul_cancel₀ _ hn]
  unfold l
  ring

end
end SedenionicHopf.DampPlateau
