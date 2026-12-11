import SedenionicHopf.MeanKernel
import SedenionicHopf.MeanAlgebra
import SedenionicHopf.MeanCutoff
import SedenionicHopf.MeanSymbol

/-!
# Fixed-scale multipliers in the scalar commutator

The reciprocal squared norm is cut off on a slightly larger annulus.
The same three types of kernel suffice at every depth. Only the first
derivative term depends on the coordinate direction.
-/

namespace SedenionicHopf.MeanMultiplier

open EuclideanWirtinger MeanNorm MeanCutoff MeanSymbol
open scoped Real ContDiff RealInnerProductSpace FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}

def band (x : Source n) : ℂ := m x

def main (x : Source n) : ℂ := -(π : ℂ)⁻¹ ^ 2 * inverse x * band x

def first (i : Axis n) (x : Source n) : ℂ :=
  -(π : ℂ)⁻¹ * Complex.I * inverse x * (⟪x,axis i⟫ : ℝ)

def second (x : Source n) : ℂ := (1 / 4 : ℂ) * (π : ℂ)⁻¹ ^ 2 * inverse x

def localized (R : ℝ) (g : Source n → ℂ) (ξ : Source n) : ℂ :=
  (↑(R ^ 2) : ℂ) * (band (R⁻¹ • ξ) * g ξ)

def Kernels (n : ℕ) (K R : ℝ) : Prop :=
  Bound (fun ξ : Source n => band (R⁻¹ • ξ)) K ∧
  Bound (fun ξ : Source n => main (R⁻¹ • ξ)) K ∧
  Bound (fun ξ : Source n => second (R⁻¹ • ξ)) K ∧
  ∀ i : Axis n, Bound (fun ξ : Source n => first i (R⁻¹ • ξ)) K

set_option maxHeartbeats 500000 in
/-- One L¹ bound for all the kernels, independent of R. -/
theorem uniform (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → Kernels n K R := by
  have hm : ContDiff ℝ ∞ (band (n := n)) :=
    Complex.ofRealCLM.contDiff.comp (smooth n)
  have hc : HasCompactSupport (band (n := n)) := by
    exact (compact n).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : ContDiff ℝ ∞ (fun x : Source n => (inverse x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (inverse_smooth n)
  have hj : HasCompactSupport (fun x : Source n => (inverse x : ℂ)) :=
    (inverse_compact n).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hb₁ : ContDiff ℝ ∞ (main (n := n)) := by
    unfold main
    exact ((contDiff_const (c := -(π : ℂ)⁻¹ ^ 2)).mul hi).mul hm
  have hc₁ : ContDiff ℝ ∞ (second (n := n)) := by
    unfold second
    exact (contDiff_const (c := (1 / 4 : ℂ) * (π : ℂ)⁻¹ ^ 2)).mul hi
  have hd₁ (i : Axis n) : ContDiff ℝ ∞ (first i) := by
    have he : ContDiff ℝ ∞ (fun x : Source n => ⟪x,axis i⟫) := contDiff_id.inner ℝ contDiff_const
    unfold first
    exact ((contDiff_const (c := -(π : ℂ)⁻¹ * Complex.I)).mul hi).mul
      (Complex.ofRealCLM.contDiff.comp he)
  obtain ⟨a,ha,ha'⟩ := MeanKernel.dilate hm hc
  obtain ⟨b,hb,hb'⟩ := MeanKernel.dilate hb₁ (by unfold main; exact hc.mul_left)
  obtain ⟨c,hc',hc''⟩ := MeanKernel.dilate hc₁ (by unfold second; exact hj.mul_left)
  have h (i : Axis n) := MeanKernel.dilate (hd₁ i) (by unfold first; exact hj.mul_left.mul_right)
  choose d hd hd' using h
  have hd0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  refine ⟨a + b + c + ∑ i, d i, by positivity, fun R hR => ?_⟩
  refine ⟨MeanAlgebra.weaken (ha' R hR) (by linarith only [ha,hb,hc',hd0]),
    MeanAlgebra.weaken (hb' R hR) (by linarith only [ha,hb,hc',hd0]),
    MeanAlgebra.weaken (hc'' R hR) (by linarith only [ha,hb,hc',hd0]), fun i => ?_⟩
  exact MeanAlgebra.weaken (hd' i R hR)
    ((Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)).trans (by linarith only [ha,hb,hc',hd0]))

theorem localize {R K A : ℝ} (hk : Kernels n K R) {g : Source n → ℂ} (hg : Bound g A) :
    Bound (localized R g) (R ^ 2 * (K * A)) :=
  MeanAlgebra.scale _ (sq_nonneg R) (MeanKernel.mul hk.1 hg)

end
end SedenionicHopf.MeanMultiplier
