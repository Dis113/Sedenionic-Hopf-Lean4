import SedenionicHopf.PacketMoments

/-!
# Lemma 20.16. Fourth moment of a thin annulus
-/

namespace SedenionicHopf.Chapter20Packet

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PacketConvolution PacketShift PacketEndpoint PacketReconstruction WindowDecay
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {d : ℕ} {ι : Type}

/-- All estimates include integrability. The smoothing kernels need only
be measurable and obey the stated positive tube majorant. -/
def Estimates (C S : ℝ) (R : ℝ) (s : Finset ι)
    (u : ι → Source 1 → ℂ) (g : ι → Source 1 → ℝ) : Prop :=
  let v (i : ι) (x : Source 1) := ‖u i x‖^2
  let V := S^2/2
  Integrable (fun x => ∑ i ∈ s, v i x) ∧
  (∫ x, ∑ i ∈ s, v i x) ≤ C*V ∧
  PacketSector.Concl s u v (fun i => conv (g i) (v i)) (C*V*Real.log (2*R))

set_option maxHeartbeats 800000 in
/-- A finite-scale version. The two frequency scales need only satisfy
the displayed inequalities. The patch bound is used at radius 5R. -/
theorem finite {c M A B P : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1)
      {d : ℕ} {G : Source 1 → Source d} {T S R r ε : ℝ},
      Good T ε G → ε ≤ 1 → 1 ≤ S → 1 ≤ R → 1+4*M ≤ r → r ≤ 2*R →
      Chapter20Patch.Bounds T S R 5 P G →
      (∀ i ∈ s, ‖θ i‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ ‖r • θ i - r • θ j‖) →
      ∀ (m : ι → Source 1 → ℂ) (g : ι → Source 1 → ℝ),
      (∀ i ∈ s, Regular R r M A (θ i) (m i)) →
      (∀ i ∈ s, Measurable (g i)) →
      (∀ i ∈ s, ∀ x, 0 ≤ g i x) → (∀ i ∈ s, ∀ x, g i x ≤ B * tube R (θ i) x) →
      Estimates C S R s (fun i => wave (deconvolved (1+(S^2)⁻¹) (field T G)) (m i)) g := by
  obtain ⟨L,hL,he⟩ := endpoint34 hc hP
  obtain ⟨D,hD,hd⟩ := shift34 hM hA
  let K := max D (B*D*(2^13*PacketTube.mass))
  have hK : 0 ≤ K := hD.le.trans (le_max_left _ _)
  obtain ⟨C,hC,hmom⟩ := PacketMoments.moments hc hM hL.le hK
  refine ⟨C,hC,?_⟩
  intro ι s θ d G T S R r ε hg hε hS hR hr hr' hp hθ hsep m g hm hgm hgn hgb
  let l := 1+(S^2)⁻¹
  let F := deconvolved l (field T G)
  let f (i) (ξ) := m i ξ * F ξ
  let a (i) := energy T S r G (θ i)
  let u (i) (x) := ‖wave F (m i) x‖^2
  have hl : 1 ≤ l := (scale hS).1
  have hF : Continuous F := continuous_D (zero_lt_one.trans_le hl) hg hε
  have hk (i) (h : i ∈ s) := PacketKernel.compact (hθ i h) (hm i h)
  have hu (i) (h : i ∈ s) : Continuous (wave F (m i)) :=
    continuous_wave hF (hm i h).1.continuous (hk i h)
  have ham (i) (_ : i ∈ s) : Measurable (a i) := PacketEndpoint.measurable hg hε S r _
  have han (i) (_ : i ∈ s) (x) : 0 ≤ a i x := PacketEndpoint.nonneg _ _ _ _ _ _
  have hb := he s θ hg hε hS hR (by linarith : 0 ≤ r) hr' hp hθ hsep
  have hi := (PacketSquare.budget s a hS hL.le ham han hb).1
  have henv (i) (h : i ∈ s) (x) :
      0 ≤ conv (profile R r l (θ i)) (a i) x :=
    PacketConvolution.nonneg (fun _ => PacketTube.tube_nonneg hR _ _) (han i h) x
  have hshift (i) (h : i ∈ s) := hd hg hε hS hR r (θ i) (hθ i h) _ (hm i h)
  refine hmom s θ hS hR hr hr' hl hθ hsep f a (fun i => conv (g i) (u i))
    (fun i h => (hm i h).1.continuous.mul hF) (fun i h => (hk i h).mul_right)
    ?_ (fun i h => (hu i h).measurable) ham han hb ?_ ?_ ?_ ?_
  · intro i h ξ hx
    exact (hm i h).2.1 ξ (left_ne_zero_of_mul hx)
  · exact fun i h => PacketConvolution.measurable (hgm i h) ((hu i h).norm.pow 2).measurable
  · exact fun i h => PacketConvolution.nonneg (hgn i h) (fun _ => sq_nonneg _)
  · exact fun i h x => (hshift i h x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (henv i h x))
  · intro i h x
    exact (PacketAverage.bound (s := shift r l (θ i)) (u := u i)
      hR (hθ i h) hD.le hB (hi i h) (han i h) (hgn i h) (fun _ => sq_nonneg _)
      (hgb i h) (hshift i h) x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (henv i h x))

/-- Uniform packet estimates of Lemma 20.16. Separation is expressed in
the Euclidean metric on the unit circle. The lower radial bound δR and
the chord separation c/R give the fixed spacing δc of the cap centers. -/
theorem lemma_20_16 {c δ M A B κ β H : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ) (hβ : 0 < β) (hH : 0 < H)
    (C₀ : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ {d : ℕ} {G : Source 1 → Source d},
    Good (Q^2) (C₀*Q^p*Real.exp (-β*Q)) G →
    ∀ {R r : ℝ}, 1 ≤ R → R^2 ≤ H*Q → 1+4*M ≤ δ*R → δ*R ≤ r → r ≤ 2*R →
    ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1),
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c/R ≤ ‖θ i - θ j‖) →
    ∀ (m : ι → Source 1 → ℂ) (g : ι → Source 1 → ℝ),
    (∀ i ∈ s, Regular R r M A (θ i) (m i)) →
    (∀ i ∈ s, Measurable (g i)) →
    (∀ i ∈ s, ∀ x, 0 ≤ g i x) → (∀ i ∈ s, ∀ x, g i x ≤ B * tube R (θ i) x) →
    let S := width κ Q
    let D := deconvolved (1+(S^2)⁻¹) (field (Q^2) G)
    Estimates C S R s (fun i => wave D (m i)) g := by
  obtain ⟨P,hP,hp⟩ := Chapter20Patch.uniform 1 hβ hκ hH C₀ 5 p
  obtain ⟨C,hC,hc'⟩ := finite (mul_pos hδ hc) hM hA hB hP.le
  refine ⟨C,hC,?_⟩
  filter_upwards [hp, width_large hκ, ExponentialAbsorption.eventually_pow_mul_exp_le C₀ p hβ]
    with Q hq hS hε
  simp only [neg_zero, zero_mul, Real.exp_zero] at hε
  intro d G hg R r hR hR' hmin hr hr' ι s θ hθ hsep m g hm hgm hgn hgb
  have hRp := zero_lt_one.trans_le hR
  refine hc' s θ hg hε hS hR (hmin.trans hr) hr' (hq hg R hRp hR') hθ ?_ m g hm hgm hgn hgb
  intro i hi j hj hne
  have hrp := (mul_pos hδ hRp).le.trans hr
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hrp]
  refine le_trans (le_of_eq ?_) (mul_le_mul hr (hsep i hi j hj hne)
    (div_nonneg hc.le hRp.le) hrp)
  field_simp
  ring

end
end SedenionicHopf.Chapter20Packet
