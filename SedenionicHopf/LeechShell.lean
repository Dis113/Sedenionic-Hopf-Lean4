import SedenionicHopf.LeechCoordinates
import SedenionicHopf.LeechOctads
import SedenionicHopf.LeechEven
import SedenionicHopf.LeechOdd
import SedenionicHopf.Chapter20ConcentrationExamples

/-!
# The 196560 shortest vectors of the Leech lattice

The even part has 1104 signed pairs and 128 choices of signs on
each of the 759 octads. Each codeword also gives 24 odd vectors.
The integer-coordinate bijection counts the actual shell used in
the metric and spectral estimates.
-/

namespace SedenionicHopf.LeechShell

open LeechWords LeechOctads LeechEven Chapter20LeechLower
  EuclideanWirtinger FourierPositive
open scoped FourierTransform

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def evenPart : Finset (Fin 24 → ℤ) := words.biUnion fiber

theorem mem_evenPart (v : Fin 24 → ℤ) : v ∈ evenPart ↔ valid 0 v := by
  rw [evenPart, Finset.mem_biUnion]
  constructor
  · rintro ⟨c,hc,hv⟩
    exact ((mem_fiber ((mem_words _).mp hc) v).mp hv).1
  intro hv
  exact ⟨bits 0 v,(mem_words _).mpr hv.2.1,(mem_fiber hv.2.1 v).mpr ⟨hv,rfl⟩⟩

private theorem count_even (w : Finset (Fin 24 → ℤ)) (hw : ∀ c ∈ w, code c)
    (h0 : (w.filter fun c => (∑ i, c i) = 0).card = 1)
    (h8 : (w.filter fun c => (∑ i, c i) = 8).card = 759) :
    (w.biUnion fiber).card = 98256 := by
  have hd : (↑w : Set (Fin 24 → ℤ)).PairwiseDisjoint fiber := by
    intro c hc d hd hcd
    refine Finset.disjoint_left.mpr fun v hv hu => hcd ?_
    exact ((mem_fiber (hw c hc) v).mp hv).2.symm.trans ((mem_fiber (hw d hd) v).mp hu).2
  have h (c) (hc : c ∈ w) := card_fiber (hw c hc)
  rw [Finset.card_biUnion hd, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, h0, h8]
  decide

theorem card_evenPart : evenPart.card = 98256 :=
  count_even words (fun c hc => (mem_words c).mp hc) card_zero card_octads

private theorem count_shell (a b : Finset (Fin 24 → ℤ))
    (ha : ∀ v, v ∈ a ↔ valid 0 v) (hb : ∀ v, v ∈ b ↔ valid 1 v) :
    shell.card = a.card + b.card := by
  have hd : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun v he ho => ?_
    have h0 := ((ha _).mp he).1 0
    have h1 := ((hb _).mp ho).1 0
    omega
  have h (v) : v ∈ a ∪ b ↔ valid 0 v ∨ valid 1 v := by
    rw [Finset.mem_union, ha, hb]
  rw [LeechCoordinates.card_eq _ h, Finset.card_union_of_disjoint hd]

theorem card_shell : shell.card = 196560 := by
  have h := count_shell evenPart LeechOdd.vectors mem_evenPart LeechOdd.mem_vectors
  rw [card_evenPart, LeechOdd.card_vectors] at h
  exact h

variable {g : SchwartzMap (Source 12) ℂ} {r : ℝ → ℝ}

/-- Explicit lower coefficient in complex dimension twelve. -/
theorem lower (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, 2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    Chapter20QuadraticLower.lower 12 4 196560 := by
  simpa only [card_shell, Nat.cast_ofNat] using leech ha h0 har hsign hrad hsharp

/-- Corollary 20.12 with the numerical Leech normalization. -/
theorem concentration (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, 2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    Chapter20Concentration.quantitative 12 4 196560 := by
  simpa only [card_shell, Nat.cast_ofNat] using
    Chapter20ConcentrationExamples.leech ha h0 har hsign hrad hsharp

end
end SedenionicHopf.LeechShell
