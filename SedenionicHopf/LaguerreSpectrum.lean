import SedenionicHopf.LaguerreSlope
import SedenionicHopf.LaguerrePhysical
import SedenionicHopf.LaguerreParity

/-!
# Planar Fourier transform of the scaled Laguerre functions

Differentiate the moment formula, then use a finite binomial identity.
This avoids exchanging the generating series with an integral.
-/

namespace SedenionicHopf.LaguerreSpectrum

open MeasureTheory GaussianFourierTest LaguerrePhysical LaguerreParity Finset
open scoped FourierTransform Topology Real

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exact Fourier integral of a squared-radius moment in dimension two. -/
theorem transform (hd : Module.finrank ℝ V = 2) (m : ℕ) {b : ℂ}
    (hb : 0 < b.re) (ξ : V) :
    𝓕 (moment m b : V → ℂ) ξ = LaguerreSlope.image m b (π^2 * (‖ξ‖:ℂ)^2) := by
  induction m generalizing b with
  | zero =>
    rw [show (moment 0 b : V → ℂ) = gaussian b by funext x; simp [moment]]
    simp only [pow_zero,one_mul,LaguerreSlope.image,Nat.factorial_zero,
      Nat.cast_one,div_one,L,zero_add,sum_range_one,Nat.choose_self,mul_one]
    simpa only [pow_one, neg_mul] using fourier_gaussian 1 (by simpa using hd) hb ξ
  | succ m ih =>
    have hne : b ≠ 0 := by intro h; simp [h] at hb
    have he : (fun z : ℂ => 𝓕 (moment m z : V → ℂ) ξ) =ᶠ[𝓝 b]
        (fun z : ℂ => LaguerreSlope.image m z (π^2 * (‖ξ‖:ℂ)^2)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb] with z hz
      exact ih hz
    exact neg_injective ((LaguerrePhysical.derivative m hb ξ).unique
      ((LaguerreSlope.derivative m hne _).congr_of_eventuallyEq he))

/-- A Schwartz realization with its literal Fourier transform. -/
def Pair (u v : V → ℂ) : Prop :=
  ∃ f : SchwartzMap V ℂ, (∀ x, f x = u x) ∧ ∀ ξ, 𝓕 f ξ = v ξ

theorem combine {u v : ℕ → V → ℂ} (h : ∀ k, Pair (u k) (v k)) (w : ℕ → ℂ) (n : ℕ) :
    Pair (fun x => ∑ k ∈ range n, w k * u k x)
      (fun ξ => ∑ k ∈ range n, w k * v k ξ) := by
  unfold Pair at *
  choose f hf hv using h
  refine ⟨∑ k ∈ range n, w k • f k, fun x => ?_, fun ξ => ?_⟩
  · change SchwartzMap.delta ℂ ℂ x _ = _
    rw [map_sum]
    simp only [map_smul,SchwartzMap.delta_apply,hf,smul_eq_mul]
  · change SchwartzMap.delta ℂ ℂ ξ (SchwartzMap.fourierTransformCLM ℂ _) = _
    rw [map_sum,map_sum]
    simp only [map_smul,SchwartzMap.delta_apply,SchwartzMap.fourierTransformCLM_apply,
      hv,smul_eq_mul]

theorem scale {u v : V → ℂ} (h : Pair u v) (c : ℂ) :
    Pair (fun x => c * u x) (fun ξ => c * v ξ) := by
  obtain ⟨f,hf,hv⟩ := h
  refine ⟨c • f,fun x => by change c * f x = _; rw [hf], fun ξ => ?_⟩
  change (SchwartzMap.fourierTransformCLM ℂ (c • f)) ξ = _
  rw [map_smul]
  exact congrArg (c * ·) (hv ξ)

theorem moment_pair (hd : Module.finrank ℝ V = 2) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Pair (moment (V := V) m b)
      (fun ξ => LaguerreSlope.image m b (π^2 * (‖ξ‖:ℂ)^2)) := by
  obtain ⟨f,hf⟩ := LaguerrePhysical.schwartz (V := V) m hb
  refine ⟨f,hf,fun ξ => ?_⟩
  rw [funext hf]
  exact transform hd m hb ξ

private def w (b : ℂ) (m k : ℕ) : ℂ :=
  (-1:ℂ)^k * m.choose k * (2*b)^k / k.factorial

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem expand (m : ℕ) (b : ℂ) (x : V) :
    (∑ k ∈ range (m+1), w b m k * moment k b x) =
      L m (2*b*(‖x‖:ℂ)^2) * gaussian b x := by
  rw [L,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [w,moment,mul_pow (2*b)]
  ring

private theorem dual_expand (m : ℕ) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    (∑ k ∈ range (m+1), w b m k * LaguerreSlope.image k b c) =
      (-1:ℂ)^m * L m (2*(c/b)) * (π/b * Complex.exp (-c/b)) := by
  rw [← doubling,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [w,LaguerreSlope.image,mul_pow (2:ℂ), show (-2:ℂ) = -1 * 2 by ring,
    mul_pow (-1:ℂ)]
  field_simp
  ring

/-- The Fourier eigenvalue is (-1)^m at the self-dual scale. -/
theorem laguerre (hd : Module.finrank ℝ V = 2) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Pair (fun x : V => L m (2*(b:ℂ)*(‖x‖:ℂ)^2) * gaussian b x)
      (fun ξ => (-1:ℂ)^m * L m (2*(π^2*(‖ξ‖:ℂ)^2/b)) *
        (π/(b:ℂ) * Complex.exp (-(π^2*(‖ξ‖:ℂ)^2)/b))) := by
  have he := combine (moment_pair hd hb) (w b m) (m+1)
  simpa only [expand,dual_expand m (show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne')] using he

end
end SedenionicHopf.LaguerreSpectrum
