import SedenionicHopf.QuadraticUpper
import SedenionicHopf.LeechShell
import SedenionicHopf.Chapter20SharpRates

/-!
# Theorem 20.2 of version 4.15. Optimal quadratic flatness

The theta upper bounds are unconditional. The matching lower bounds
use the sharp radial Schwartz tests of the manuscript. The error bound
in the normalized formula is uniform in all sufficiently large q.
-/

namespace SedenionicHopf.Chapter20Quadratic

open Filter MeasureTheory EuclideanWirtinger FourierPositive PolarizedMultiplier
  QuadraticUpper QuadraticPadding QuadraticAverage
open scoped Real FourierTransform InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {μ K : ℝ}

/-- The external Fourier input with a radial profile, in the normalization
of the corresponding equality of Theorem 20.1. -/
def RadialTest (n : ℕ) (radius ratio : ℝ) : Prop :=
  ∃ (g : SchwartzMap (Source n) ℂ) (r : ℝ → ℝ), HasNonnegativeFourier g ∧
    0 < (𝓕 g 0).re ∧ (∀ x, (g x).im = 0) ∧ (∀ x, radius ≤ ‖x‖ → (g x).re ≤ 0) ∧
    (∀ x, (g x).re = r ‖x‖) ∧ (g 0).re = ratio * (𝓕 g 0).re

theorem toTest {radius ratio : ℝ} (h : RadialTest n radius ratio) :
    Chapter20SharpRates.Test n radius ratio := by
  obtain ⟨g,_,ha,h0,hr,hs,_,he⟩ := h
  exact ⟨g,ha,h0,hr,hs,he⟩

/-- Equation const33 and both bounds through arbitrary target dimensions. -/
def optimal (n : ℕ) (μ K : ℝ) : Prop :=
  Chapter20QuadraticLower.lower n μ K ∧ upper n μ K ∧ upperPowers n μ K ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
      |(cost n (q ^ n)).toReal / (q * Real.exp (-(π * μ / 2) * q)) -
        π * μ * Real.sqrt K| ≤ C / q

theorem combine [NeZero n] (hμ : 0 < μ) (hl : Chapter20QuadraticLower.lower n μ K)
    (hu : upperPowers n μ K) : optimal n μ K :=
  ⟨hl,padded hu,hu,asymptotic hμ hl hu⟩

/-- Version for an arbitrary principally polarized covolume-one lattice
and a sharp radial test at radius one. -/
theorem lattice [NeZero n] {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (ht : RadialTest n 1 (μ ^ n)) (hμ : 0 < μ)
    (b : Basis ι ℝ (Source n)) (B : ι → ι → ℤ)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    (hB : ∀ i j, (⟪b j,b i⟫_ℂ).im = B i j)
    (s : Finset (ι → ℤ)) (hcard : 0 < s.card)
    (hmin : ∀ i, i ≠ 0 → μ ≤ ‖point b i‖ ^ 2)
    (hs : ∀ i, i ∈ s ↔ ‖point b i‖ ^ 2 = μ) : optimal n μ s.card := by
  obtain ⟨_,_,ha,h0,har,hsign,hrad,hsharp⟩ := ht
  exact combine hμ (Chapter20QuadraticLower.lattice ha h0 har hsign hrad hμ hsharp
    b hvol s hmin hs) (powers b B hμ hmin s hs hcard hB hvol)

theorem planar_upper : upperPowers 1 (2 / √3) 6 := by
  have h := powers TriangularShell.basis TriangularShell.B (by positivity : 0 < 2 / √3)
    TriangularShell.minimum TriangularShell.shell TriangularShell.mem_shell
    (by rw [TriangularShell.card_shell]; decide) TriangularShell.integral TriangularShell.volume_basis
  simpa only [TriangularShell.card_shell, Nat.cast_ofNat] using h

theorem e8_upper : upperPowers 4 2 240 := by
  have h := powers PolarizedE8Basis.basis PolarizedE8.B (by norm_num : (0 : ℝ) < 2)
    PolarizedE8.minimum E8Shell.shell E8Shell.mem_shell (by rw [E8Shell.card_shell]; decide)
    PolarizedE8.integral PolarizedE8Basis.volume_basis
  simpa only [E8Shell.card_shell, Nat.cast_ofNat] using h

theorem leech_upper : upperPowers 12 4 196560 := by
  have h := powers PolarizedLeechBasis.basis PolarizedLeechGram.B (by norm_num : (0 : ℝ) < 4)
    Chapter20SpecialLattices.leech_minimum Chapter20LeechLower.shell Chapter20LeechLower.mem_shell
    Chapter20LeechLower.card_pos Chapter20SpecialLattices.leech_integral PolarizedLeechBasis.volume_basis
  simpa only [LeechShell.card_shell, Nat.cast_ofNat] using h

/-- All three floor bounds are independent of the sharp tests. -/
theorem upper_all : upper 1 (2 / √3) 6 ∧ upper 4 2 240 ∧ upper 12 4 196560 :=
  ⟨padded planar_upper,padded e8_upper,padded leech_upper⟩

theorem planar (ht : RadialTest 1 1 (2 / √3)) : optimal 1 (2 / √3) 6 := by
  have h := lattice (by simpa only [pow_one] using ht : RadialTest 1 1 ((2 / √3) ^ 1))
    (by positivity) TriangularShell.basis TriangularShell.B TriangularShell.volume_basis
    TriangularShell.integral TriangularShell.shell (by rw [TriangularShell.card_shell]; decide)
    TriangularShell.minimum TriangularShell.mem_shell
  simpa only [TriangularShell.card_shell, Nat.cast_ofNat] using h

theorem e8 (ht : RadialTest 4 (√2) 1) : optimal 4 2 240 := by
  obtain ⟨_,_,ha,h0,har,hsign,hrad,hsharp⟩ := ht
  rw [one_mul] at hsharp
  exact combine (by norm_num) (Chapter20QuadraticLower.e8 ha h0 har hsign hrad hsharp) e8_upper

theorem leech (ht : RadialTest 12 2 1) : optimal 12 4 196560 := by
  obtain ⟨_,_,ha,h0,har,hsign,hrad,hsharp⟩ := ht
  rw [one_mul] at hsharp
  exact combine (by norm_num) (LeechShell.lower ha h0 har hsign hrad hsharp) leech_upper

theorem planar_asymptotic (ht : RadialTest 1 1 (2 / √3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
      |(cost 1 d).toReal / (d * Real.exp (-(π / √3) * d)) - 2 * √2 * π| ≤ C / d := by
  have he : π * (2 / √3) / 2 = π / √3 := by ring
  have hc : π * (2 / √3) * √6 = 2 * √2 * π := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  simpa only [he, hc, pow_one] using (planar ht).2.2.2

/-- The three rows of the table in Theorem 20.2, with the same
external sharp radial tests that suffice for Theorem 20.1. -/
theorem theorem_20_2 (h1 : RadialTest 1 1 (2 / √3)) (h4 : RadialTest 4 (√2) 1)
    (h12 : RadialTest 12 2 1) :
    optimal 1 (2 / √3) 6 ∧ optimal 4 2 240 ∧ optimal 12 4 196560 :=
  ⟨planar h1,e8 h4,leech h12⟩

end
end SedenionicHopf.Chapter20Quadratic
