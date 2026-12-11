import SedenionicHopf.SpherePair

/-!
# Average the bound for the original pairing in Theorem 20.19

Apply Fubini to the original finite sum. The projected factors of the
correction enter only in individual rows and can use arbitrary L² representatives.
-/

namespace SedenionicHopf.SphereRemove

open MeasureTheory Filter EuclideanWirtinger Finset SphereWindow SpherePair
  OuterProjection
open OuterBudget (Bound)
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {ι : Type}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)
variable {R D : ℝ} {χ : Source n → ℝ}

theorem total_mem (s : Finset ι) (a : ι → L²) : MemLp (total s a) 2 :=
  memLp_finset_sum _ (f := fun i x => a i x) fun _ _ => Lp.memLp _

/-- Fubini for the original pairing is sufficient. No joint choice of
measurable representatives of the directional projections is required. -/
theorem remove (hR : 0 < R) (hm : Measurable χ) (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (s : Finset ι) (a : ι → L²) (f : L²)
    {Z : E → ℝ} (hz : Bound (gamma n R) Z D)
    (hle : ∀ᵐ y ∂gamma n R, Integrable (term (fun x => χ (scaled R y x)) f (total s a)) →
      ‖∫ x, term (fun z => χ (scaled R y z)) f (total s a) x‖ ≤ Z y) :
    ‖∫ x, f x * conj (total s a x)‖ ≤ D := by
  let G (t : E × E) := term (fun z => χ (scaled R t.1 z)) f (total s a) t.2
  have hg : Integrable G (plane n R) := by
    have j := (Lp.memLp f).norm.integrable_mul (total_mem s a).norm
    have ha : Measurable (total s a) :=
      Finset.measurable_sum _ fun i _ => (Lp.stronglyMeasurable (a i)).measurable
    have hf := (Lp.stronglyMeasurable f).measurable
    have hm' : Measurable G := by
      have hc : Measurable (fun x => conj (total s a x)) :=
        Complex.continuous_conj.measurable.comp ha
      have hs : Measurable (fun t : E × E => χ (scaled R t.1 t.2)) := by
        unfold scaled
        fun_prop
      exact (hs.pow_const (2:ℕ)).smul ((hf.mul hc).comp measurable_snd)
    refine (SphereWindow.product hR hi j).1.mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    unfold G
    rw [term,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      norm_mul,RCLike.norm_conj,Pi.mul_apply]
  have he : (∫ t, G t ∂plane n R) = ∫ x, f x * conj (total s a x) := by
    rw [plane,integral_prod_symm _ hg]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [G,term]
    rw [integral_smul_const,normalize hR (fun z => χ z ^ 2),hn,one_smul]
  rw [← he,plane,integral_prod _ hg]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hg.integral_prod_left.norm hz.1 ?_).trans hz.2.2)
  filter_upwards [hle,hg.prod_right_ae] with y hy hi using hy hi

/-- At almost every center the weighted energy is bounded by Z. Combine
that scalar majorant with the exact half-space energy and the damped
pairing cost. This also covers a vanishing input. -/
theorem pairing {c U T A : ℝ} {k : ℕ} {s : Finset ι} {θ : ι → E}
    {a : ι → L²} {f : L²} {F : E → L²}
    (hR : 0 < R) (hm : Measurable χ) (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hF : ∀ y, ∀ᵐ x, F y x = (SphereLog.H k R A f (y,x) : ℂ))
    (ht : SphereIntegral.Averaged R (SpherePairing.term R χ f s θ a F) T)
    (hl : SphereRestriction.Localized χ R c D s θ a f)
    {Z : E → ℝ} (hz : Bound (gamma n R) Z U)
    (hv : ∀ᵐ y ∂gamma n R, Bound volume
      (costEnergy s (fun x => χ (scaled R y x)) a (fun i => project (θ i) (F y))) (Z y)) :
    ‖∫ x, f x * conj (total s a x)‖ ≤ T + 2 * (Real.sqrt D * Real.sqrt U) := by
  have h := OuterBudget.add ht.2.1 (OuterBudget.scale (by norm_num : (0:ℝ) ≤ 2)
    (OuterBudget.pair (SphereWindow.average hl.1) hz))
  apply remove hR hm hi hn s a f h
  filter_upwards [SphereBudget.rows hl.1,hv] with y hu hy
  intro hj
  have hp : ∀ᵐ x, ∀ i ∈ s, 0 ≤ (project (θ i) (F y) x).re := by
    apply (ae_ball_iff s.countable_toSet).mpr
    intro i hmem
    have hne : θ i ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ i hmem]; norm_num)
    filter_upwards [project_real_ae hne (hF y)] with x hx
    rw [hx]
    exact div_nonneg (SphereHeight.nonneg _ _ _) (by norm_num)
  exact SpherePair.estimate hj le_rfl hp (hl.2 k A y (F y) (hF y)) hu hy

end
end SedenionicHopf.SphereRemove
