import SedenionicHopf.QuadraticModes
import SedenionicHopf.QuadraticMatrix

/-!
# From directional cosine modes to the sharp quadratic coefficient

Polarization costs a factor four per error entry. The Hilbert–Schmidt
norm costs a further factor n. Young's inequality with a scale set by
the leading coefficient preserves this additive error after averaging.
-/

namespace SedenionicHopf.QuadraticModeCost

open EuclideanWirtinger ProjectiveHolomorphic ProjectiveMetric MetricDiscrepancy
  QuadraticAverage QuadraticMatrix
open scoped Real InnerProductSpace

noncomputable section

variable {n d : ℕ} {ι : Type*} {f : Source n → Projectivization ℂ (Source d)}

private theorem triangle (A B : Fin n → Fin n → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ j k, ‖A j k - B j k‖ ≤ ε) :
    Real.sqrt (∑ j, ∑ k, ‖A j k‖ ^ 2) ≤ Real.sqrt (∑ j, ∑ k, ‖B j k‖ ^ 2) + n * ε := by
  let V (M : Fin n → Fin n → ℂ) : EuclideanSpace ℂ (Fin n × Fin n) :=
    (WithLp.equiv 2 ((Fin n × Fin n) → ℂ)).symm fun p => M p.1 p.2
  have hv (M) : ‖V M‖ = Real.sqrt (∑ j, ∑ k, ‖M j k‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
    rfl
  have herr : ‖V A - V B‖ ≤ n * ε := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _p : Fin n × Fin n, ε ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2
      _ = _ := by simp; ring
  rw [← hv, ← hv]
  exact (norm_le_insert' (V A) (V B)).trans (add_le_add_left herr _)

private theorem young {x y S D e : ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (h : x ≤ y + D * e) :
    x ^ 2 ≤ (1 + D / S) * y ^ 2 + D * (S + D) * e ^ 2 := by
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  have he : (1 + D / S) * y ^ 2 + D * (S + D) * e ^ 2 =
      (y + D * e) ^ 2 + (D / S) * (y - S * e) ^ 2 := by field_simp; ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

private theorem young_sqrt {x y S D e : ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (h : x ≤ Real.sqrt y + D * e) (hy : 0 ≤ y) :
    x ^ 2 ≤ (1 + D / S) * y + D * (S + D) * e ^ 2 := by
  simpa only [Real.sq_sqrt hy] using young hS hD hx h

private theorem scaled (s : Finset ι) (A : ι → Fin n → Fin n → ℂ)
    (w : ι → ℂ) (t : ℝ) :
    (∑ j, ∑ k, ‖∑ i ∈ s, w i * ((t : ℂ) * A i j k)‖ ^ 2) =
      t ^ 2 * ∑ j, ∑ k, ‖∑ i ∈ s, w i * A i j k‖ ^ 2 := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (w _) (t : ℂ), ← Finset.mul_sum, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- A uniform additive error on the norm enters the final root mean
square with coefficient one, including when the scale e vanishes. -/
theorem additive (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (φ : ι → Source n →L[ℝ] ℝ) (A : ι → Fin n → Fin n → ℂ)
    (hinj : Set.InjOn φ ↑s) {S D e : ℝ} (hS : 0 < S) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hsize : (∑ i ∈ s, ∑ j, ∑ k, ‖A i j k‖ ^ 2) = (S * e) ^ 2)
    (h : ∀ x, hs f x ≤ Real.sqrt (∑ j, ∑ k,
      ‖∑ i ∈ s, (Real.cos (φ i x) : ℂ) * A i j k‖ ^ 2) + D * e) :
    cost n d ≤ ENNReal.ofReal ((S + D) * e) := by
  let t := Real.sqrt (1 + D / S)
  let B := fun i j k => (t : ℂ) * A i j k
  have ht : t ^ 2 = 1 + D / S := Real.sq_sqrt (by positivity)
  have hh (x) : hs f x ^ 2 ≤ (∑ j, ∑ k,
      ‖∑ i ∈ s, (Real.cos (φ i x) : ℂ) * B i j k‖ ^ 2) + D * (S + D) * e ^ 2 := by
    unfold B
    rw [scaled, ht]
    exact young_sqrt hS hD (hs_nonneg f x) (h x)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (QuadraticModes.cost_le_cos hf s φ B hinj hh).trans_eq ?_
  have hb : (∑ i ∈ s, ∑ j, ∑ k, ‖B i j k‖ ^ 2) =
      (1 + D / S) * (S * e) ^ 2 := by
    rw [← hsize, ← ht]
    simp only [B, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  rw [hb, show (1 + D / S) * (S * e) ^ 2 + D * (S + D) * e ^ 2 = ((S + D) * e) ^ 2 by
    field_simp; ring, Real.sqrt_sq (by positivity)]

/-- The loss is independent of the cardinality and radius of the shell. -/
def loss (n _K : ℕ) (_μ C : ℝ) : ℝ := 4 * n * C

theorem loss_nonneg (n K : ℕ) {μ C : ℝ} (_hμ : 0 < μ) (hC : 0 ≤ C) :
    0 ≤ loss n K μ C := by unfold loss; positivity

private theorem size (s : Finset ι) (v : ι → Source n) (a : ι → ℝ) {μ q e : ℝ}
    (hv : ∀ i ∈ s, ‖v i‖ ^ 2 = μ) (ha : ∀ i ∈ s, |a i| = π * q * e) :
    (∑ i ∈ s, ∑ j, ∑ k, ‖amplitude (a i) (v i) j k‖ ^ 2) =
      (π * μ * Real.sqrt s.card * q * e) ^ 2 := by
  have hh (i) (hi : i ∈ s) : (∑ j, ∑ k, ‖amplitude (a i) (v i) j k‖ ^ 2) =
      (π * q * e) ^ 2 * μ ^ 2 := by
    rw [amplitude_sq, hv i hi, ← sq_abs, ha i hi]
  rw [Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private theorem pointwise (hf : ∀ x, HasHolomorphicLiftAt f x)
    (s : Finset ι) (v : ι → Source n) (φ : ι → Source n →L[ℝ] ℝ) (a : ι → ℝ)
    {C e : ℝ} (he : 0 ≤ e) (hC : 0 ≤ C)
    (h : ∀ x u : Source n, ‖u‖ ≤ 1 → |projectiveDirectionalMetric f x u - ‖u‖ ^ 2 -
      ∑ i ∈ s, a i * Real.cos (φ i x) * ‖⟪v i,u⟫_ℂ‖ ^ 2| ≤ C * e) (x : Source n) :
    hs f x ≤ Real.sqrt (∑ j, ∑ k,
      ‖∑ i ∈ s, (Real.cos (φ i x) : ℂ) * amplitude (a i) (v i) j k‖ ^ 2) + 4 * n * C * e := by
  have hh := entry (hf x) s v (fun i => a i * Real.cos (φ i x)) (h x)
  have hm (i) (j k : Fin n) :
      amplitude (a i * Real.cos (φ i x)) (v i) j k =
        (Real.cos (φ i x) : ℂ) * amplitude (a i) (v i) j k := by
    rw [amplitude, amplitude, Complex.ofReal_mul]
    ring
  simp only [hm] at hh
  rw [hs, show 4 * n * C * e = n * (4 * (C * e)) by ring]
  exact triangle (fun j k => form f x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
    (fun j k => ∑ i ∈ s, (Real.cos (φ i x) : ℂ) * amplitude (a i) (v i) j k) (by positivity) hh

/-- The sharp shell coefficient from a uniform directional estimate.
The error constant depends only on the source dimension and C. -/
theorem bound (hf : ∀ x, HasHolomorphicLiftAt f x) (s : Finset ι) (hs : 0 < s.card)
    (v : ι → Source n) (φ : ι → Source n →L[ℝ] ℝ) (a : ι → ℝ) (hinj : Set.InjOn φ ↑s)
    {μ q e C : ℝ} (hμ : 0 < μ) (hq : 1 ≤ q) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hv : ∀ i ∈ s, ‖v i‖ ^ 2 = μ) (ha : ∀ i ∈ s, |a i| = π * q * e)
    (h : ∀ x u : Source n, ‖u‖ ≤ 1 → |projectiveDirectionalMetric f x u - ‖u‖ ^ 2 -
      ∑ i ∈ s, a i * Real.cos (φ i x) * ‖⟪v i,u⟫_ℂ‖ ^ 2| ≤ C * e) :
    cost n d ≤ ENNReal.ofReal ((π * μ * Real.sqrt s.card + loss n s.card μ C / q) * q * e) := by
  have hqp := zero_lt_one.trans_le hq
  have hS : 0 < π * μ * Real.sqrt s.card * q := by positivity
  rw [add_mul, div_mul_cancel₀ _ hqp.ne']
  exact additive hf s φ (fun i => amplitude (a i) (v i)) hinj hS
    (loss_nonneg n s.card hμ hC) he (size s v a hv ha) (pointwise hf s v φ a he hC h)

end
end SedenionicHopf.QuadraticModeCost
