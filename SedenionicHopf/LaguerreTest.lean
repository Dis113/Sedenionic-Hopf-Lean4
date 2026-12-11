import SedenionicHopf.LaguerreSpectrum
import SedenionicHopf.RationalSign
import SedenionicHopf.BargmannInput

/-!
# The scaled planar Fourier pair from finite Laguerre parity

S and T below are the monomial coefficients of the products RS and RT
of Lemma 20.21. All finite interpolation data are explicit hypotheses.
-/

namespace SedenionicHopf.LaguerreTest

open EuclideanWirtinger LaguerreParity LaguerreSpectrum GaussianFourierTest
  Finset RationalSign FourierPositive FourierTestMargin
open scoped FourierTransform Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

local notation "E" => Source 1

variable {n : ℕ} {S T : ℕ → ℝ} {p q : ℝ → ℝ} {a : ℝ}

private theorem cast_L (m : ℕ) (t : ℝ) : ((L m t : ℝ):ℂ) = L m (t:ℂ) := by
  unfold L
  push_cast
  rfl

private theorem left (hp : ∀ t, p t = LaguerreParity.eval n (S+T) t) (a : ℝ) (x : E) :
    ((p 0 : ℂ)⁻¹ * ∑ k ∈ range n, ((coeff n (S+T) k : ℝ):ℂ) *
      (L k (2*((a/2:ℝ):ℂ)*(‖x‖:ℂ)^2) * gaussian ((a/2:ℝ):ℂ) x)) =
      primal a p x := by
  unfold primal
  rw [hp (a * ‖x‖ ^ 2), synthesis]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_neg,Complex.ofReal_pow,cast_L,Complex.ofReal_ofNat,gaussian]
  rw [show 2 * ((a:ℂ)/2) = a by ring, show -(↑a / 2:ℂ) * (‖x‖:ℂ)^2 =
    -(a:ℂ) * (‖x‖:ℂ)^2 / 2 by ring]
  simp_rw [← mul_assoc, ← sum_mul]
  ring

private theorem right (a : ℝ) (hs : ∀ k < n, Odd k → coeff n S k = 0)
    (ht : ∀ k < n, Even k → coeff n T k = 0)
    (hq : ∀ t, q t = LaguerreParity.eval n (S-T) t) (p : ℝ → ℝ) (ξ : E) :
    ((p 0 : ℂ)⁻¹ * ∑ k ∈ range n, ((coeff n (S+T) k : ℝ):ℂ) *
      ((-1:ℂ)^k * L k (2*(π^2*(‖ξ‖:ℂ)^2/((a/2:ℝ):ℂ))) *
        (π/((a/2:ℝ):ℂ) * Complex.exp (-(π^2*(‖ξ‖:ℂ)^2)/((a/2:ℝ):ℂ))))) =
      dual a p q ξ := by
  unfold dual
  rw [hq,signed_synthesis hs ht]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_neg,Complex.ofReal_pow,cast_L,Complex.ofReal_ofNat,Complex.ofReal_one]
  rw [show 2 * ((π:ℂ)^2 * (‖ξ‖:ℂ)^2/(a/2)) = 4 * π^2 * (‖ξ‖:ℂ)^2/a by ring,
    show -((π:ℂ)^2 * (‖ξ‖:ℂ)^2)/(a/2) = -2 * π^2 * (‖ξ‖:ℂ)^2/a by ring]
  have he (k : ℕ) (z u y : ℂ) : z * ((-1)^k * u * y) = (-1)^k * z * u * y := by ring
  simp_rw [he,← sum_mul]
  ring

/-- The scaled Fourier pair in the proof of Lemma 20.21, including normalization at zero. -/
theorem pair (ha : 0 < a) (hs : ∀ k < n, Odd k → coeff n S k = 0)
    (ht : ∀ k < n, Even k → coeff n T k = 0)
    (hp : ∀ t, p t = LaguerreParity.eval n (S+T) t)
    (hq : ∀ t, q t = LaguerreParity.eval n (S-T) t) :
    Pair (primal a p) (dual a p q) := by
  have hd : Module.finrank ℝ E = 2 := by simpa using BargmannInput.dim 1
  have h := scale (combine (laguerre hd (half_pos ha))
    (fun k => ((coeff n (S+T) k : ℝ):ℂ)) n) ((p 0:ℂ)⁻¹)
  simpa only [left hp a, right a hs ht hq p] using h

end
end SedenionicHopf.LaguerreTest
