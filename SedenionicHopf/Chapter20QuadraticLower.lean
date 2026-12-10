import SedenionicHopf.Chapter20Slope
import SedenionicHopf.FourierScaling
import SedenionicHopf.TriangularShell
import SedenionicHopf.E8Shell
import SedenionicHopf.LatticeKissing

/-!
# Lower bound for the quadratic cost of Theorem 20.2

At a sharp radial test the shortest-shell count replaces the slope
ratio from Theorem 20.11. The same finite-dimensional bound holds
for every center and map, and for the global cost.
-/

namespace SedenionicHopf.Chapter20QuadraticLower

open Filter MeasureTheory Metric EuclideanWirtinger ProjectiveHolomorphic FourierScaling
  FourierPositive FourierTestMargin ExponentialAbsorption PolarizedMultiplier ShellScales
open scoped Topology Real FourierTransform ENNReal

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
  {a : SchwartzMap (Source n) ℂ} {r : ℝ → ℝ} {μ K : ℝ}

/-- Quantitative lower bound through all target dimensions. -/
def lower (n : ℕ) (μ K : ℝ) : Prop :=
  ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ d : ℕ in atTop,
    let Q := dimensionScale n d
    let δ := (π * μ * Real.sqrt K - F / Q) * Q * Real.exp (-(π * μ / 2) * Q)
    ENNReal.ofReal δ ≤ QuadraticAverage.cost n d ∧
      ∀ (c : Source n) (f : Source n → Projectivization ℂ (Source d)),
      (∀ x ∈ ball c (Q ^ 3), HasHolomorphicLiftAt f x) →
      ENNReal.ofReal δ ≤ QuadraticBall.rms f c (Q ^ 3)

private theorem of_slope
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hl : squaredLength a = μ)
    (h1 : r 1 = 0) (hd : deriv r 1 < 0) (hK : 2 * n * r 0 / (-deriv r 1) = K) :
    lower n μ K := by
  obtain ⟨F,hF,he⟩ := Chapter20LocalSlope.local_lower ha h0 har hsign hrad h1 hd
  simp only [exponent_eq,hl,hK] at he
  refine ⟨F,hF,?_⟩
  filter_upwards [he,eventually_gt_atTop (0 : ℕ)] with d h hd'
  have hq := pow_pos (dimensionScale_pos n hd') 3
  exact ⟨QuadraticAverage.cost_lower hq h,fun c f => QuadraticBall.lower hq h f c⟩

/-- In particular the normalized global cost has the asserted lower limit. -/
theorem liminf_lower (h : lower n μ K) :
    ENNReal.ofReal (π * μ * Real.sqrt K) ≤ liminf (fun d : ℕ =>
      let Q := dimensionScale n d
      QuadraticAverage.cost n d / ENNReal.ofReal (Q * Real.exp (-(π * μ / 2) * Q))) atTop := by
  obtain ⟨F,_,he⟩ := h
  let L := π * μ * Real.sqrt K
  have hq := tendsto_dimensionScale n (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht : Tendsto (fun d : ℕ => L - F / dimensionScale n d) atTop (𝓝 L) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hq).const_mul F)
  rw [← (ENNReal.tendsto_ofReal ht).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [he,eventually_gt_atTop (0 : ℕ)] with d hcost hd
  let Q := dimensionScale n d
  have hQ : 0 < Q := dimensionScale_pos n hd
  have hp : 0 < Q * Real.exp (-(π * μ / 2) * Q) := by positivity
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_ne_zero_iff.mpr hp))
    (.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul' hp.le, ← mul_assoc]
  exact hcost.1

/-- The lower bound at the target sizes used for the theta construction. -/
theorem perfect_powers (h : lower n μ K) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ q : ℕ in atTop,
      ENNReal.ofReal ((π * μ * Real.sqrt K - F / q) * q * Real.exp (-(π * μ / 2) * q)) ≤
        QuadraticAverage.cost n (q ^ n) := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨F,hF,?_⟩
  filter_upwards [(tendsto_pow_atTop (NeZero.ne n)).eventually he] with q hq
  have hQ : dimensionScale n (q ^ n) = q := by
    rw [dimensionScale, Nat.cast_pow, one_div,
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (NeZero.ne n)]
  simpa only [hQ] using hq.1

omit [NeZero n] in
/-- Convert a sharp test at the lattice's actual minimum distance
to the normalization used in Theorem 20.11. -/
theorem rescale (hμ : 0 < μ) {g : SchwartzMap (Source n) ℂ}
    (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, √μ ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    ∃ (a : SchwartzMap (Source n) ℂ) (u : ℝ → ℝ),
      HasNonnegativeFourier a ∧ 0 < (𝓕 a 0).re ∧ (∀ x, (a x).im = 0) ∧
      (∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0) ∧ (∀ x, (a x).re = u ‖x‖) ∧
      (a 0).re = μ ^ n * (𝓕 a 0).re := by
  have ht : 0 < (√μ)⁻¹ := by positivity
  refine ⟨dilate g _ ht, fun t => r (√μ * t), dilate_hasNonnegativeFourier ha _ ht,
    fourier_dilate_zero_pos h0 _ ht, dilate_real har _ ht, ?_, ?_, ?_⟩
  · intro x hx
    rw [dilate_apply, inv_inv]
    apply hsign
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hx
  · intro x
    rw [dilate_apply, inv_inv, hrad, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [dilate_zero, fourier_dilate_zero, Complex.smul_re, smul_eq_mul,
      BargmannInput.dim, inv_pow, pow_mul, Real.sq_sqrt hμ.le, hsharp,
      mul_inv_cancel_left₀ (pow_ne_zero _ hμ.ne')]

/-- Lower half of Theorem 20.2 for any covolume-one lattice with a
sharp radial Fourier test. No derivative hypothesis on the profile is needed. -/
theorem lattice (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hμ : 0 < μ)
    (hsharp : (a 0).re = μ ^ n * (𝓕 a 0).re)
    (b : Basis ι ℝ (Source n)) (hvol : volume.real (ZSpan.fundamentalDomain b) = 1)
    (s : Finset (ι → ℤ)) (hmin : ∀ i, i ≠ 0 → μ ≤ ‖point b i‖ ^ 2)
    (hs : ∀ i, i ∈ s ↔ ‖point b i‖ ^ 2 = μ) :
    lower n μ s.card := by
  obtain ⟨h1,_,hd,hK⟩ := LatticeKissing.kissing33 ha h0 hsign hrad hμ hsharp b hvol s hmin hs
  exact of_slope ha h0 har hsign hrad (LatticeKissing.length_eq ha h0 hμ hsharp) h1 hd hK

/-- Planar lower bound with the explicit leading coefficient for every
sufficiently large integer target size, assuming the sharp radial test. -/
theorem planar {a : SchwartzMap (Source 1) ℂ}
    (ha : HasNonnegativeFourier a) (h0 : 0 < (𝓕 a 0).re)
    (har : ∀ x, (a x).im = 0) (hsign : ∀ x, 1 ≤ ‖x‖ → (a x).re ≤ 0)
    (hrad : ∀ x, (a x).re = r ‖x‖) (hsharp : (a 0).re = (2 / √3) * (𝓕 a 0).re) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ d : ℕ in atTop,
      let δ := (2 * √2 * π - F / d) * d * Real.exp (-(π / √3) * d)
      ENNReal.ofReal δ ≤ QuadraticAverage.cost 1 d ∧
        ∀ (c : Source 1) (f : Source 1 → Projectivization ℂ (Source d)),
        (∀ x ∈ ball c ((d : ℝ) ^ 3), HasHolomorphicLiftAt f x) →
        ENNReal.ofReal δ ≤ QuadraticBall.rms f c ((d : ℝ) ^ 3) := by
  have h := lattice ha h0 har hsign hrad (by positivity : 0 < 2 / √3) (by simpa using hsharp)
    TriangularShell.basis TriangularShell.volume_basis TriangularShell.shell
    TriangularShell.minimum TriangularShell.mem_shell
  rw [TriangularShell.card_shell, Nat.cast_ofNat] at h
  have he : π * (2 / √3) / 2 = π / √3 := by ring
  have hc : π * (2 / √3) * √6 = 2 * √2 * π := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  simpa only [lower, he, hc, dimensionScale, Nat.cast_one, div_one, Real.rpow_one] using h

/-- Lower bound for E₈ with the sharp radial Fourier test in its
natural normalization, using the verified count of 240 shortest vectors. -/
theorem e8 {g : SchwartzMap (Source 4) ℂ}
    (ha : HasNonnegativeFourier g) (h0 : 0 < (𝓕 g 0).re)
    (har : ∀ x, (g x).im = 0) (hsign : ∀ x, √2 ≤ ‖x‖ → (g x).re ≤ 0)
    (hrad : ∀ x, (g x).re = r ‖x‖) (hsharp : (g 0).re = (𝓕 g 0).re) :
    lower 4 2 240 := by
  obtain ⟨a,u,ha',h0',har',hsign',hu,hsharp'⟩ :=
    rescale (by norm_num : (0 : ℝ) < 2) ha h0 har hsign hrad hsharp
  have h := lattice ha' h0' har' hsign' hu (by norm_num : (0 : ℝ) < 2) hsharp'
    PolarizedE8Basis.basis PolarizedE8Basis.volume_basis E8Shell.shell
    PolarizedE8.minimum E8Shell.mem_shell
  simpa only [E8Shell.card_shell, Nat.cast_ofNat] using h

end
end SedenionicHopf.Chapter20QuadraticLower
