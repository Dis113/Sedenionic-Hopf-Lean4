import SedenionicHopf.Chapter20Lattice
import SedenionicHopf.PolarizedE8
import SedenionicHopf.PolarizedLeechBasis
import SedenionicHopf.PolarizedLeechGram
import SedenionicHopf.PolarizedLeechMinimum

/-!
# Proposition 20.6 in complex dimensions four and twelve

Both witnesses are explicit real bases in complex Euclidean space. The
determinants, integral polarizations and minima are proved on those bases.
No classification of lattices or optimality of a packing is required.
-/

namespace SedenionicHopf.Chapter20SpecialLattices

open Filter MeasureTheory EuclideanWirtinger ProjectiveCapacity
  PolarizedMultiplier Chapter20Lattice ExponentialAbsorption
open scoped InnerProductSpace Real

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

theorem leech_integral (i j : Fin 24) :
    (⟪PolarizedLeechBasis.basis j, PolarizedLeechBasis.basis i⟫_ℂ).im =
      PolarizedLeechGram.B i j := by
  rw [PolarizedLeechBasis.coe_basis]
  exact PolarizedLeechGram.integral i j

theorem leech_minimum (r : Fin 24 → ℤ) (hr : r ≠ 0) :
    (4 : ℝ) ≤ ‖point PolarizedLeechBasis.basis r‖ ^ 2 := by
  have hp := mt (PolarizedSpan.point_eq_zero PolarizedLeechBasis.basis r).mp hr
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hp)
  rw [PolarizedLeechBasis.coe_basis] at hs ⊢
  have he := PolarizedLeechGram.scaled_norm r
  have hpos : 0 < (∑ i, PolarizedLeechData.coord r i ^ 2 : ℤ) := by
    exact_mod_cast (show 0 < ((∑ i, PolarizedLeechData.coord r i ^ 2 : ℤ) : ℝ) by linarith)
  have hl : (32 : ℤ) ≤ ∑ i, PolarizedLeechData.coord r i ^ 2 := by
    have := PolarizedLeechGram.evenness r
    have := PolarizedLeechMinimum.length_ne_sixteen r
    omega
  have h : (32 : ℝ) ≤ ((∑ i, PolarizedLeechData.coord r i ^ 2 : ℤ) : ℝ) := by exact_mod_cast hl
  linarith only [h, he]

theorem leech_minimum_attained :
    ∃ r : Fin 24 → ℤ, r ≠ 0 ∧ ‖point PolarizedLeechBasis.basis r‖^2 = 4 := by
  rw [PolarizedLeechBasis.coe_basis]
  exact PolarizedLeechGram.length_four

theorem e8_liminf :
    π ≤ liminf (fun d : ℕ => -Real.log (1 - capacity 4 d) / dimensionScale 4 d) atTop := by
  have h := lattice_liminf PolarizedE8Basis.basis PolarizedE8.integral
    PolarizedE8Basis.volume_basis (by norm_num : (0 : ℝ) < 2) PolarizedE8.minimum
  convert h using 1
  ring

theorem leech_liminf :
    2 * π ≤ liminf (fun d : ℕ => -Real.log (1 - capacity 12 d) / dimensionScale 12 d) atTop := by
  have h := lattice_liminf PolarizedLeechBasis.basis leech_integral
    PolarizedLeechBasis.volume_basis (by norm_num : (0 : ℝ) < 4) leech_minimum
  convert h using 1
  ring

/-- The general estimate with its attained minimum, together with both
special lower limits of Proposition 20.6. -/
theorem proposition_20_6 {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {n : ℕ} [NeZero n] (b : Basis ι ℝ (Source n)) {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j)
    (hvol : volume.real (ZSpan.fundamentalDomain b) = 1) :
    (∃ r : ι → ℤ, r ≠ 0 ∧ let μ := ‖point b r‖ ^ 2
      0 < μ ∧ (∀ s, s ≠ 0 → μ ≤ ‖point b s‖ ^ 2) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → let q : ℝ := (⌊dimensionScale n d⌋₊ : ℝ)
        1 - capacity n d ≤ C * q * Real.exp (-(π * μ / 2) * q)) ∧
    π ≤ liminf (fun d : ℕ => -Real.log (1 - capacity 4 d) / dimensionScale 4 d) atTop ∧
    2 * π ≤ liminf (fun d : ℕ => -Real.log (1 - capacity 12 d) / dimensionScale 12 d) atTop := by
  obtain ⟨r, hr, hp, hm, hg, _⟩ := proposition_20_6_lattice b hB hvol
  exact ⟨⟨r, hr, hp, hm, hg⟩, e8_liminf, leech_liminf⟩

end
end SedenionicHopf.Chapter20SpecialLattices
