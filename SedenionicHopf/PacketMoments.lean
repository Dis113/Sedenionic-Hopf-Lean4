import SedenionicHopf.PacketSquare
import SedenionicHopf.PacketAverage
import SedenionicHopf.PacketFourth
import SedenionicHopf.PacketSector

/-!
# From shifted packet bounds to the three global moments
-/

namespace SedenionicHopf.PacketMoments

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet PacketTube PacketConvolution PacketShift
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type} {S R r l L K c M : ℝ}

/-- The same estimate for a function and for any smaller nonnegative function. -/
private theorem dominated {u v : Source 1 → ℝ} (hm : Measurable u) (hn : ∀ x, 0 ≤ u x)
    (hv : Integrable v) (hu : ∀ x, u x ≤ v x) :
    Integrable u ∧ (∫ x, u x) ≤ ∫ x, v x := by
  have hi : Integrable u := hv.mono' hm.aestronglyMeasurable (Eventually.of_forall
    fun x => (Real.norm_of_nonneg (hn x)).trans_le (hu x))
  exact ⟨hi,integral_mono hi hv hu⟩

private theorem factor {F : Source 1 → ℝ} (t : Finset ι) (v : ι → Source 1 → ℝ)
    (hm : ∀ i ∈ t, Measurable (v i)) (hn : ∀ i ∈ t, ∀ x, 0 ≤ v i x)
    (hu : ∀ x, (∑ i ∈ t, v i x) ≤ K * F x)
    (hi : Integrable (fun x => F x^2)) {X : ℝ} (hx : (∫ x, F x^2) ≤ X) :
    Integrable (fun x => (∑ i ∈ t, v i x)^2) ∧
      (∫ x, (∑ i ∈ t, v i x)^2) ≤ K^2 * X := by
  have hd (x) : (∑ i ∈ t, v i x)^2 ≤ K^2 * F x^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i h => hn i h x) (hu x) _
  obtain ⟨hi',he⟩ := dominated ((Finset.measurable_sum _ hm).pow_const 2)
    (fun _ => sq_nonneg _) (hi.const_mul _) hd
  rw [integral_const_mul] at he
  exact ⟨hi',he.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))⟩

set_option maxHeartbeats 800000 in
/-- The cost of removing the sector restriction is absolute. No
multiplicity bound depending on the number of caps occurs here. -/
theorem moments (hc : 0 < c) (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (s : Finset ι) (θ : ι → Source 1) {S R r l : ℝ},
    1 ≤ S → 1 ≤ R → 1+4*M ≤ r → r ≤ 2*R → 1 ≤ l →
    (∀ i ∈ s, ‖θ i‖ = 1) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → c ≤ ‖r • θ i - r • θ j‖) →
    ∀ (f : ι → Source 1 → ℂ) (a v : ι → Source 1 → ℝ),
    (∀ i ∈ s, Continuous (f i)) → (∀ i ∈ s, HasCompactSupport (f i)) →
    (∀ i ∈ s, ∀ ξ, f i ξ ≠ 0 → ξ ∈ cap R r M (θ i)) →
    (∀ i ∈ s, Measurable (𝓕⁻ (f i))) →
    (∀ i ∈ s, Measurable (a i)) → (∀ i ∈ s, ∀ x, 0 ≤ a i x) →
    (∀ x, (∑ i ∈ s, a i x) ≤ L * Real.exp (-π * ‖x‖^2 / S^2)) →
    (∀ i ∈ s, Measurable (v i)) → (∀ i ∈ s, ∀ x, 0 ≤ v i x) →
    (∀ i ∈ s, ∀ x, ‖𝓕⁻ (f i) x‖^2 ≤ K * conv (profile R r l (θ i)) (a i) x) →
    (∀ i ∈ s, ∀ x, v i x ≤ K * conv (profile R r l (θ i)) (a i) x) →
    let u (i : ι) (x : Source 1) := ‖𝓕⁻ (f i) x‖^2
    Integrable (fun x => ∑ i ∈ s, u i x) ∧
    (∫ x, ∑ i ∈ s, u i x) ≤ C * (S^2/2) ∧
    PacketSector.Concl s (fun i => 𝓕⁻ (f i)) u v (C * (S^2/2) * Real.log (2*R)) := by
  obtain ⟨D,hD,hd⟩ := PacketFourth.sector hc hM
  obtain ⟨E,hE,he⟩ := PacketSector.combine
  let X := K^2 * (L^2 * PacketDyadic.C)
  let Y := (D+1)*X
  let C := 2*(K * mass * L + E*Y + 1)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) PacketDyadic.C_nonneg)
  have hY : 0 ≤ Y := mul_nonneg (by positivity) hX
  have hm := mass_nonneg
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro ι s θ S R r l hS hR hr hr' hl hθ hsep f a v hf hk hcap hmF ha hn hb hv hvn hu hw u
  let F (i) := conv (profile R r l (θ i)) (a i)
  obtain ⟨hi,ht⟩ := PacketSquare.budget s a hS hL ha hn hb
  have hum (i) (h : i ∈ s) : Measurable (u i) := (hmF i h).norm.pow_const 2
  have hj (i) (h : i ∈ s) : Integrable (u i) ∧ (∫ x, u i x) ≤ K*mass * ∫ z, a i z := by
    obtain ⟨hq,hq'⟩ := profile_mass hR (hθ i h) r l
    obtain ⟨ht',htot⟩ := total hq (hi i h)
    obtain ⟨hui,hua⟩ := dominated (hum i h) (fun _ => sq_nonneg _) (ht'.const_mul K) (hu i h)
    refine ⟨hui,hua.trans ?_⟩
    rw [integral_const_mul,htot,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hK) (integral_nonneg (hn i h))
  have hlog : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  refine ⟨integrable_finset_sum s (fun i h => (hj i h).1), ?_, ?_⟩
  · rw [integral_finset_sum _ (fun i h => (hj i h).1)]
    refine (Finset.sum_le_sum (fun i h => (hj i h).2)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (ht s (fun _ h => h)).2 (mul_nonneg hK hm)).trans ?_
    have hbig : K*mass*L ≤ C/2 := by unfold C; linarith only [mul_nonneg hE.le hY]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hbig (sq_nonneg S)).trans_eq (by ring)
  · let W := X*S^2*Real.log (2*R)
    have hW : 0 ≤ W := by unfold W; positivity
    have hsector (t : Finset ι) (hs : t ⊆ s)
        (htheta : ∀ i ∈ t, ∀ j ∈ t, ‖θ i - θ j‖ ≤ 1) :
        PacketSector.Concl t (fun i => 𝓕⁻ (f i)) u v ((D+1)*W) := by
      obtain ⟨hi',hx⟩ := PacketSquare.sector t θ a hR (by linarith : 0 ≤ r) hr' hl
        (fun i h => hθ i (hs h)) htheta (fun i h => hi i (hs h))
        (fun i h => ha i (hs h)) (fun i h => hn i (hs h)) hL (ht t hs).1 (ht t hs).2
      have fac (b : ι → Source 1 → ℝ) (hb' : ∀ i ∈ s, Measurable (b i))
          (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hbb : ∀ i ∈ s, ∀ x, b i x ≤ K * F i x) :
          Integrable (fun x => (∑ i ∈ t, b i x)^2) ∧ (∫ x, (∑ i ∈ t, b i x)^2) ≤ W := by
        have hh (x) : (∑ i ∈ t, b i x) ≤ K * ∑ i ∈ t, F i x := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i h => hbb i (hs h) x
        obtain ⟨hfi,hfe⟩ := factor t b (fun i h => hb' i (hs h))
          (fun i h => hbn i (hs h)) hh hi' hx
        exact ⟨hfi,hfe.trans_eq (by unfold W X; ring)⟩
      obtain ⟨hui,hue⟩ := fac u hum (fun _ _ _ => sq_nonneg _) hu
      obtain ⟨hvi,hve⟩ := fac v hv hvn hw
      obtain ⟨hfi,_,hfe⟩ := hd t θ hR hr hr' (fun i h => hθ i (hs h))
        (fun i h j hj => hsep i (hs h) j (hs hj)) htheta f
        (fun i h => hf i (hs h)) (fun i h => hk i (hs h)) (fun i h => hcap i (hs h))
        (fun i h => (hj i (hs h)).1)
      have hbig : W ≤ (D+1)*W := by linarith only [mul_nonneg hD.le hW]
      exact ⟨hfi,hui,hvi,(hfe.trans (mul_le_mul_of_nonneg_left hue hD.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hW),hue.trans hbig,hve.trans hbig⟩
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he s θ _ u v (by positivity : 0 ≤ (D+1)*W)
      hθ (fun i h => (hmF i h).aestronglyMeasurable)
      (fun i h => (hum i h).aestronglyMeasurable)
      (fun i h => (hv i h).aestronglyMeasurable) hsector
    have hbig : E*((D+1)*W) ≤ C*(S^2/2)*Real.log (2*R) := by
      have hcl : E*Y ≤ C/2 := by unfold C; linarith only [mul_nonneg (mul_nonneg hK hm) hL]
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcl (sq_nonneg S)) hlog).trans_eq (by ring))
      unfold W Y
      ring
    exact ⟨h1,h2,h3,h4.trans hbig,h5.trans hbig,h6.trans hbig⟩

end
end SedenionicHopf.PacketMoments
