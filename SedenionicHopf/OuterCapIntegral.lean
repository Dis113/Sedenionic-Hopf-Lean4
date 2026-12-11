import SedenionicHopf.OuterCapLine
import SedenionicHopf.OuterWindow

/-!
# From contraction on almost every line to the weighted angular estimate

We take the supremum of the windowed packet energy on each line
separately. Fubini is only applied to the original integrands, so no
measurability of a family of suprema is required.
-/

namespace SedenionicHopf.OuterCapIntegral

open MeasureTheory Filter EuclideanWirtinger Packet PacketConvolution OuterWindow
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

open private OuterCap.continuous_inverse from SedenionicHopf.OuterCap

variable {M R : ℝ} {θ : Source 1}

def line (θ : Source 1) (t s : ℝ) : Source 1 := s • θ + t • J θ

/-- The input is real and the projected output may be complex. -/
def Contract (θ : Source 1) (w : Source 1 → ℂ) (H : Source 1 → ℝ) : Prop :=
  ∀ᵐ t : ℝ, (∫ s, ‖w (line θ t s)‖^2) ≤ ∫ s, H (line θ t s)^2

private theorem fiber {p q u v : ℝ → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s)
    (h : ∀ s s', p s ≤ q s') (hi : Integrable u) (hj : Integrable v)
    (hk : Integrable fun s => q s * v s) (hc : (∫ s, u s) ≤ ∫ s, v s) :
    (∫ s, p s * u s) ≤ ∫ s, q s * v s := by
  let d := sSup (Set.range p)
  have hd (s : ℝ) : p s ≤ d :=
    le_csSup ⟨q 0, Set.forall_mem_range.mpr (fun r => h r 0)⟩ (Set.mem_range_self s)
  have he (s : ℝ) : d ≤ q s :=
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (fun r => h r s))
  calc
    _ ≤ ∫ s, d * u s := integral_mono_of_nonneg
      (Eventually.of_forall fun s => mul_nonneg (hp s) (hu s)) (hi.const_mul _)
      (Eventually.of_forall fun s => mul_le_mul_of_nonneg_right (hd s) (hu s))
    _ ≤ ∫ s, d * v s := by
      rw [integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hc ((hp 0).trans (hd 0))
    _ ≤ _ := integral_mono (hj.const_mul _) hk fun s =>
      mul_le_mul_of_nonneg_right (he s) (hv s)

/-- Weighted comparison between line-contractive outputs and inputs.
The pointwise hypothesis compares *distinct* points on the same line. -/
theorem transfer (hθ : ‖θ‖ = 1) {p q : Source 1 → ℝ} {w : Source 1 → ℂ}
    {H : Source 1 → ℝ} (hp : ∀ x, 0 ≤ p x) (h : ∀ x x', ⟪x-x',J θ⟫ = 0 → p x ≤ q x')
    (hw : Integrable fun x => ‖w x‖^2) (hh : Integrable fun x => H x ^ 2)
    (hi : Integrable fun x => p x * ‖w x‖^2) (hj : Integrable fun x => q x * H x ^ 2)
    (hc : Contract θ w H) :
    (∫ x, p x * ‖w x‖^2) ≤ ∫ x, q x * H x ^ 2 := by
  obtain ⟨A,hm,ha⟩ := PacketChart.chart θ hθ
  have he : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hs {f : Source 1 → ℝ} (hf : Integrable f) :
      Integrable (f ∘ A) ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb he).mpr hf
  have ht := hs hi
  have hk := hs hj
  rw [← hm.integral_comp he, ← hm.integral_comp he (fun x => q x * H x ^ 2)]
  refine (integral_prod_symm _ ht).trans_le (le_trans ?_ (integral_prod_symm _ hk).symm.le)
  apply integral_mono_ae ht.integral_prod_right hk.integral_prod_right
  filter_upwards [(hs hw).prod_left_ae, (hs hh).prod_left_ae, hk.prod_left_ae, hc]
    with t hu hv hq ht'
  have ha' (s : ℝ) : A (s,t) = line θ t s := ha _
  simp only [Function.comp_apply, ha'] at hu hv hq ⊢
  refine fiber (p := p ∘ line θ t) (q := q ∘ line θ t)
    (fun s => hp _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_ hu hv hq ht'
  intro s s'
  apply h
  simp only [line, inner_sub_left, inner_add_left, real_inner_smul_left,
    (ComplexStructure.canonical 1).inner_self_J, J, mul_zero, zero_add, sub_self]

/-- The estimate used before summing the angular correction over caps.
Both integrability and the bound are supplied on the output side. -/
theorem weighted (hM : 0 ≤ M) {L : ℝ} {χ : Source 1 → ℝ}
    (hm : Measurable χ) (hχ : ∀ z, (1+‖z‖)^12 * χ z ^ 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (r : ℝ) (θ : Source 1), ‖θ‖ = 1 →
      ∀ f : Source 1 → ℂ, Integrable f → (∀ ξ, f ξ ≠ 0 → ξ ∈ cap R r M θ) →
      ∀ (y : Source 1) (w : Source 1 → ℂ) (H : Source 1 → ℝ),
      let B := conv (tube R θ) (fun z => ‖𝓕⁻ f z‖^2)
      Integrable (fun x => ‖w x‖^2) → Integrable (fun x => H x ^ 2) → Contract θ w H →
      Integrable (fun x => bracket R y x ^ 12 * B x * H x ^ 2) →
      Integrable (fun x => χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2 * ‖w x‖^2) ∧
      (∫ x, χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2 * ‖w x‖^2) ≤
        C * ∫ x, bracket R y x ^ 12 * B x * H x ^ 2 := by
  obtain ⟨C,hC,hb⟩ := OuterCapLine.windowed hM hχ
  refine ⟨C,hC,?_⟩
  intro R hR r θ hθ f hf hs y w H B hw hh hc hi
  let p (x) := χ (scaled R y x)^2 * ‖𝓕⁻ f x‖^2
  have hp (x) : 0 ≤ p x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm' : Measurable p :=
    ((hm.comp (show Continuous (scaled R y) by unfold scaled; fun_prop).measurable).pow_const
      2).mul ((OuterCap.continuous_inverse hf).norm.pow 2).measurable
  have ht : Integrable fun x => p x * ‖w x‖^2 := by
    refine hw.bdd_mul hm'.aestronglyMeasurable ⟨L * (∫ ξ, ‖f ξ‖)^2, fun x => ?_⟩
    have hl (z) : χ z ^ 2 ≤ L := (le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))).trans (hχ z)
    rw [Real.norm_of_nonneg (hp x)]
    unfold p
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
    exact mul_le_mul (hl _) (pow_le_pow_left₀ (norm_nonneg _)
      (FourierPositive.norm_transform_le volume f _) _) (sq_nonneg _)
      ((sq_nonneg _).trans (hl 0))
  refine ⟨ht,?_⟩
  rw [← integral_const_mul]
  simp only [← mul_assoc]
  refine transfer (q := fun x => C * bracket R y x ^ 12 * B x) hθ hp
    (hb hR r θ hθ f hf hs y) hw hh ht ?_ hc
  simpa only [← mul_assoc] using hi.const_mul C

end
end SedenionicHopf.OuterCapIntegral
