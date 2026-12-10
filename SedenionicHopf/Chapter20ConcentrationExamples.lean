import SedenionicHopf.Chapter20Concentration
import SedenionicHopf.Chapter20LeechLower

/-!
# Corollary 20.12 for the three lattices in Theorem 20.2

The Fourier inputs have the same normalization as in the corresponding
lower bounds. In real dimension 24 the constant uses the actual shell.
-/

namespace SedenionicHopf.Chapter20ConcentrationExamples

open EuclideanWirtinger FourierPositive Chapter20Concentration Chapter20QuadraticLower
open scoped Real FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {r : ℝ → ℝ}

theorem planar {a : SchwartzMap (Source 1) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hsharp : (a 0).re = (2 / √3) * (𝓕 a 0).re) :
    quantitative 1 (2 / √3) 6 := by
  have h := corollary_20_12 ha h0 har hsign hrad (by positivity : 0 < 2 / √3)
    (by simpa using hsharp) TriangularShell.basis TriangularShell.volume_basis
    TriangularShell.shell TriangularShell.minimum TriangularShell.mem_shell
  simpa only [TriangularShell.card_shell, Nat.cast_ofNat] using h

theorem e8 {g : SchwartzMap (Source 4) ℂ}
    (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, √2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    quantitative 4 2 240 := by
  obtain ⟨a,u,ha',h0',har',hsign',hu,hsharp'⟩ :=
    rescale (by norm_num : (0 : ℝ) < 2) ha h0 har hsign hrad hsharp
  have h := corollary_20_12 ha' h0' har' hsign' hu (by norm_num : (0 : ℝ) < 2) hsharp'
    PolarizedE8Basis.basis PolarizedE8Basis.volume_basis E8Shell.shell
    PolarizedE8.minimum E8Shell.mem_shell
  simpa only [E8Shell.card_shell, Nat.cast_ofNat] using h

theorem leech {g : SchwartzMap (Source 12) ℂ}
    (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, 2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    quantitative 12 4 Chapter20LeechLower.shell.card := by
  have hs : ∀ x, √4 ≤ ‖x‖ → (g x).re ≤ 0 := by
    rwa [show √4 = 2 by norm_num]
  obtain ⟨a,u,ha',h0',har',hsign',hu,hsharp'⟩ :=
    rescale (by norm_num : (0 : ℝ) < 4) ha h0 har hs hrad hsharp
  exact corollary_20_12 ha' h0' har' hsign' hu (by norm_num) hsharp'
    PolarizedLeechBasis.basis PolarizedLeechBasis.volume_basis Chapter20LeechLower.shell
    Chapter20SpecialLattices.leech_minimum Chapter20LeechLower.mem_shell

end
end SedenionicHopf.Chapter20ConcentrationExamples
