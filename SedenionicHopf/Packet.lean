import SedenionicHopf.BargmannInput
import SedenionicHopf.RestrictPlane

/-!
# Planar frequency packets for Lemma 20.16

The two real coordinates of a complex number are the normalized
radial and transverse frequency variables. The derivative bound
includes order zero. All measures below are Euclidean volumes.
-/

namespace SedenionicHopf.Packet

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
open scoped Real FourierTransform RealInnerProductSpace ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

abbrev J := (ComplexStructure.canonical 1).J

def point (R r : ℝ) (θ : Source 1) (z : ℂ) : Source 1 :=
  (r+z.re/R) • θ + z.im • J θ

def cap (R r M : ℝ) (θ : Source 1) : Set (Source 1) :=
  {ξ | |⟪ξ,θ⟫ - r| ≤ M / R ∧ |⟪ξ,J θ⟫| ≤ M}

def weight (R H : ℝ) (θ x : Source 1) : ℝ :=
  1 + |⟪x,θ⟫|/R + |⟪x,J θ⟫|/H

def tube (R : ℝ) (θ x : Source 1) : ℝ :=
  R⁻¹ * (weight R 1 θ x ^ 12)⁻¹

def center (r l : ℝ) (θ : Source 1) : Source 1 := -(r/l) • J θ

def shift (r l : ℝ) (θ : Source 1) : Source 1 := (1/2:ℝ) • center r l θ

/-- A smooth multiplier supported in a normalized square, with uniform
derivatives through order twelve in the rescaled variables. -/
def Regular (R r M A : ℝ) (θ : Source 1) (m : Source 1 → ℂ) : Prop :=
  ContDiff ℝ ∞ m ∧ (∀ ξ, m ξ ≠ 0 → ξ ∈ cap R r M θ) ∧
    ∀ k : ℕ, k ≤ 12 → ∀ z : ℂ, ‖iteratedFDeriv ℝ k (m ∘ point R r θ) z‖ ≤ A

def tilted (l : ℝ) (h : Source 1) (m : Source 1 → ℂ) (ξ : Source 1) : ℂ :=
  m ξ * (Real.exp (π*‖ξ - l • J h‖^2/(2*l)) : ℂ)

def wave (D m : Source 1 → ℂ) : Source 1 → ℂ := 𝓕⁻ (fun ξ => m ξ * D ξ)

end
end SedenionicHopf.Packet
