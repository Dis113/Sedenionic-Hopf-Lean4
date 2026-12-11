import SedenionicHopf.TubeCentered

/-!
# Theorem 20.19 of version 4.15. Both estimates in (hopfpack39)

The same Hopf circles, multipliers and packets satisfy the outward tail
bound, both packet bounds, and the pairing for the centered test.
All the constants are uniform over the bands and the target dimension.
-/

namespace SedenionicHopf.Chapter20ShiftedTubes

open MeasureTheory Filter EuclideanWirtinger BargmannInput WindowDecay Finset
  HopfDirections Chapter20HopfDirections OuterProjectionFourier DampPlateau TubeStability
open scoped Real FourierTransform RealInnerProductSpace ComplexConjugate ContDiff

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ}
local notation "E" => Source n
local notation "L²" => Lp ℂ 2 (volume : Measure E)

private theorem scales (n : ℕ) {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    ∀ᶠ Q : ℝ in atTop,
      let S := width κ Q
      let R := Real.sqrt (μ * Q + 1)
      100*(24+1) ≤ R ∧ 10 ≤ S ∧ 2*(n:ℝ) ≤ S ∧ R ≤ S := by
  have hs : Tendsto (width κ) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/2)).const_mul_atTop hκ
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((100*(24+1))^2/μ),
    eventually_ge_atTop ((μ+1)/κ^2),hs.eventually (eventually_ge_atTop 10),
    hs.eventually (eventually_ge_atTop (2*(n:ℝ)))] with Q hQ ht hu hS hSn
  intro S R
  have hp := zero_lt_one.trans_le hQ
  have he : R^2 = μ*Q+1 := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ hμ] at ht
  rw [div_le_iff₀ (by positivity : 0 < κ^2)] at hu
  refine ⟨le_of_sq_le_sq (by linarith only [ht,he]) (Real.sqrt_nonneg _),hS,hSn,?_⟩
  apply le_of_sq_le_sq _ (le_trans (by norm_num : (0:ℝ) ≤ 10) hS)
  calc
    R^2 ≤ (μ+1)*Q := by linarith
    _ ≤ Q*κ^2*Q := mul_le_mul_of_nonneg_right hu hp.le
    _ = κ^2 * Q^2 := by ring
    _ ≤ κ^2 * Q^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide)) (sq_nonneg _)
    _ = S^2 := (width_sq _ hp.le).symm

/-- The two estimates use V = (S²/2)ⁿ and M = R^(2n-2). The second
integral squares the sum of all the positive averages, including all
cross terms. The direction set works simultaneously for every band. -/
theorem hopfpack39 (hn : 2 ≤ n) {B κ μ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hμ : 0 < μ) (C : ℝ) (p : ℕ) :
    ∃ K A H D U : ℝ, 0 < K ∧ 0 < A ∧ 0 < H ∧ 0 < D ∧ 0 < U ∧ ∀ᶠ Q : ℝ in atTop,
    let S := width κ Q
    let R := Real.sqrt (μ * Q + 1)
    let l := 1 + (S^2)⁻¹
    let V := (S^2/2)^n
    ∃ (s : Finset E) (t : Finset ℂ), Sample R K s t ∧
    ∀ j : ℕ, (j:ℝ) ≤ R^2/2 →
    let r := l*Real.sqrt (R^2-j)
    let θ := fun i : E × ℂ => i.2 • i.1
    ∃ m : E × ℂ → E → ℝ, Covered (Tube.order n) R l j A H (s ×ˢ t) θ m ∧
    ∀ {d : ℕ} {G : E → Source d} {Φ : E → ℂ},
      Good (Q^2) (C * Q^p * Real.exp (-B*Q)) G →
      Integrable Φ → 𝓕 Φ = MeanRemainder.spectrum (Q^2) S R G →
      ∃ (f : L²) (a : E × ℂ → L²), Integrable f ∧
        (∫ x, ‖f x‖) = factor R r l * (∫ x, ‖Φ x‖) ∧
        (∀ᵐ ξ, fourier f ξ = factor R r l * 𝓕 Φ ξ) ∧
        (∀ i ∈ s ×ˢ t, ∀ᵐ ξ, fourier (a i) ξ = (m i ξ : ℂ) * fourier f ξ) ∧
        (∑ i ∈ s ×ˢ t, ∫ ξ in {ξ | r-(24+2)/R ≤ ⟪ξ,θ i⟫}, ‖fourier f ξ‖^2) ≤ D*V ∧
        (∑ i ∈ s ×ˢ t, ∫ x, ‖a i x‖^2) ≤ D*V ∧
        Integrable (fun x => (∑ i ∈ s ×ˢ t, average R (a i) (θ i) x)^2) ∧
        (∫ x, (∑ i ∈ s ×ˢ t, average R (a i) (θ i) x)^2) ≤ U * R^(2*n-2) * V ∧
        SliceNeed.part R l V Φ j ≤ ‖∫ x, f x * conj (∑ i ∈ s ×ˢ t, a i x)‖ / V := by
  obtain ⟨K,A,H,D,hK,hA,hH,hD,hd⟩ :=
    Chapter20HopfDirections.packets hn hB hκ hμ C p (Tube.order n)
  obtain ⟨P,hP,hp⟩ := Chapter20Patch.patch33 n hB hκ hμ C 5 p
  obtain ⟨U,hU,hu⟩ := TubeCentered.square hn hP hA hK
  refine ⟨K,A,H,D,U,hK,hA,hH,hD,hU,?_⟩
  filter_upwards [hd,hp,scales n hκ hμ,ExponentialAbsorption.eventually_pow_mul_exp_le C p hB]
    with Q hq hpatch hscale hε
  simp only [neg_zero,zero_mul,Real.exp_zero] at hε
  intro S R l V
  obtain ⟨hR,hS,hSn,hRS⟩ := hscale
  obtain ⟨s,t,hs,hj⟩ := hq
  refine ⟨s,t,hs,?_⟩
  obtain ⟨_,_,_,_,_,_,hcard,_,hθ,hsep,_⟩ := hs
  intro j hj' r θ
  obtain ⟨m,hm,hf⟩ := hj j hj'
  refine ⟨m,hm,?_⟩
  intro d G Φ hg hi hΦ
  obtain ⟨f,a,hf',hN,hF,ha,ht,he,hpart⟩ := hf hg hi hΦ
  obtain ⟨hi',hsq⟩ := hu hR hS hSn hRS (Nat.cast_nonneg j) hj' hg hε (hpatch hg)
    hcard hθ hsep hm hΦ hF ha
  exact ⟨f,a,hf',hN,hF,ha,ht,he,hi',hsq,hpart⟩

end
end SedenionicHopf.Chapter20ShiftedTubes
