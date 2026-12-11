import SedenionicHopf.RestrictArc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From one arc to the entire planar annulus

The four signed choices of the vertical coordinate give a cover, with
the same outer circle in all charts. The rotation of the test is handled
by a volume-preserving real linear equivalence.
-/

namespace SedenionicHopf.RestrictCover

open MeasureTheory RestrictArc

noncomputable section

/-- The enlarged annulus in equation `restrict33`. -/
def annulus (R l j : ℝ) : Set (ℝ × ℝ) :=
  {x | j - 10 ≤ R ^ 2 - (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 ∧
    R ^ 2 - (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 ≤ j + 11}

theorem measurableSet_annulus (R l j : ℝ) : MeasurableSet (annulus R l j) := by
  have hs : Measurable (fun x : ℝ × ℝ => R ^ 2 - (x.1 ^ 2 + x.2 ^ 2) / l ^ 2) := by
    fun_prop
  exact (measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_const)

theorem measurableSet_arc (R l j : ℝ) : MeasurableSet (arc R l j) := by
  unfold arc
  simp_rw [← and_assoc]
  exact (measurableSet_annulus R l j).inter (measurableSet_le measurable_const measurable_snd)

theorem measurableSet_exterior (R l L : ℝ) : MeasurableSet (exterior R l L) := by
  have hs : Measurable (fun x : ℝ × ℝ => (x.1 ^ 2 + x.2 ^ 2) / l ^ 2) := by fun_prop
  exact measurableSet_lt measurable_const hs

private abbrev Plane := ℝ × ℝ
private def neg : Plane ≃ₗ[ℝ] Plane := LinearEquiv.neg ℝ
private def swap : Plane ≃ₗ[ℝ] Plane := LinearEquiv.prodComm ℝ ℝ ℝ

variable {R l j C : ℝ} {F : ℝ × ℝ → ℝ}

private theorem subset (hR : 10 ≤ R) (hl : 1 ≤ l) (hj' : j ≤ R ^ 2 / 2) :
    annulus R l j ⊆ (arc R l j ∪ neg '' arc R l j) ∪
      (swap '' arc R l j ∪ (swap.trans neg) '' arc R l j) := by
  rintro ⟨u,v⟩ ⟨ha,hb⟩
  change j - 10 ≤ R ^ 2 - (u ^ 2 + v ^ 2) / l ^ 2 at ha
  change R ^ 2 - (u ^ 2 + v ^ 2) / l ^ 2 ≤ j + 11 at hb
  rcases cover hR hl hj' hb with hv | hv | hu | hu
  · exact Or.inl (Or.inl ⟨ha,hb,hv⟩)
  · refine Or.inl (Or.inr ⟨(-u,-v), ?_, ?_⟩)
    · simpa only [arc, Set.mem_setOf_eq, neg_sq] using And.intro ha (And.intro hb hv)
    · change (- -u,- -v) = (u,v)
      simp
  · refine Or.inr (Or.inl ⟨(v,u), ?_, rfl⟩)
    simpa only [arc, Set.mem_setOf_eq, add_comm (v ^ 2)] using And.intro ha (And.intro hb hu)
  · refine Or.inr (Or.inr ⟨(-v,-u), ?_, ?_⟩)
    · simpa only [arc, Set.mem_setOf_eq, neg_sq, add_comm (v ^ 2)] using And.intro ha (And.intro hb hu)
    · change (- -u,- -v) = (u,v)
      simp

private theorem integral_union_le (hf : Integrable F) (hn : ∀ x, 0 ≤ F x)
    (s t : Set Plane) : (∫ x in s ∪ t, F x) ≤ (∫ x in s, F x) + ∫ x in t, F x := by
  rw [← integral_add_measure hf.integrableOn hf.integrableOn]
  exact integral_mono_measure (Measure.restrict_union_le s t) (Filter.Eventually.of_forall hn)
    (Integrable.add_measure hf.integrableOn hf.integrableOn)

/-- A uniform bound on the four charts controls the full annular mass. -/
theorem bound (hR : 10 ≤ R) (hl : 1 ≤ l) (hj' : j ≤ R ^ 2 / 2)
    (hf : Integrable F) (hn : ∀ x, 0 ≤ F x)
    (h : ∀ A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), MeasurePreserving A volume volume →
      (∀ x, (A x).1 ^ 2 + (A x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2) →
      (∫ x in arc R l j, F (A x)) ≤ C) :
    (∫ x in annulus R l j, F x) ≤ 4 * C := by
  have hc (A : Plane ≃ₗ[ℝ] Plane) (hm : MeasurePreserving A volume volume)
      (he : ∀ x, (A x).1 ^ 2 + (A x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2) :
      (∫ x in A '' arc R l j, F x) ≤ C := by
    have hemb : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [hm.setIntegral_image_emb hemb]
    exact h A hm he
  have h₀ : (∫ x in arc R l j, F x) ≤ C :=
    h (LinearEquiv.refl ℝ _) (MeasurePreserving.id _) (fun _ => rfl)
  have h₁ : MeasurePreserving neg volume volume := by
    have hp := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact hp.prod hp
  have h₂ : MeasurePreserving swap volume volume := Measure.measurePreserving_swap
  have h₃ : MeasurePreserving (swap.trans neg) volume volume := h₁.comp h₂
  have e₁ (x : Plane) : (neg x).1 ^ 2 + (neg x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    change (-x.1) ^ 2 + (-x.2) ^ 2 = _
    rw [neg_sq, neg_sq]
  have e₂ (x : Plane) : (swap x).1 ^ 2 + (swap x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := add_comm _ _
  have e₃ (x : Plane) : ((swap.trans neg) x).1 ^ 2 + ((swap.trans neg) x).2 ^ 2 =
      x.1 ^ 2 + x.2 ^ 2 := (e₁ (swap x)).trans (e₂ x)
  refine (integral_mono_measure (Measure.restrict_mono (subset hR hl hj') le_rfl)
    (Filter.Eventually.of_forall hn) hf.integrableOn).trans ?_
  refine (integral_union_le hf hn _ _).trans ?_
  rw [show 4 * C = (C + C) + (C + C) by ring]
  exact add_le_add ((integral_union_le hf hn _ _).trans (add_le_add h₀ (hc neg h₁ e₁)))
    ((integral_union_le hf hn _ _).trans (add_le_add (hc swap h₂ e₂) (hc _ h₃ e₃)))

end
end SedenionicHopf.RestrictCover
