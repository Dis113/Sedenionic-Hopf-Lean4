import SedenionicHopf.PolarizedMultiplier
import SedenionicHopf.PolarizedGaussian
import Mathlib.Analysis.Complex.Basic

/-!
# The lattice series in Proposition 20.6

Writing each term as a translated Gaussian kernel times a multiplier
makes the reindexing argument for automorphy a direct application of
the cocycle identity. Reproduction on a fundamental cell is separate.
-/

namespace SedenionicHopf.PolarizedKernel

open Real PolarizedMultiplier
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [LinearOrder ι] in
theorem point_neg (b : ι → E) (r : ι → ℤ) : point b (-r) = -point b r := by
  simp [point, Finset.sum_neg_distrib]

theorem chi_neg (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) :
    chi q B (-r) = chi q B r := by
  simp [chi, upper]

theorem conj_chi (q : ℕ) (B : ι → ι → ℤ) (r : ι → ℤ) :
    conj (chi q B r) = chi q B r := by
  simp [chi]

def kernelTerm (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) (r : ι → ℤ) : ℂ :=
  multiplier q b B r (z - point b r) *
    ((q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪w, z - point b r⟫_ℂ))

def kernel (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) : ℂ :=
  ∑' r, kernelTerm n q b B z w r

theorem kernelTerm_eq (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) (r : ι → ℤ) :
    kernelTerm n q b B z w r =
      (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪w, z⟫_ℂ) *
        (chi q B r * Complex.exp (π * (q : ℂ) *
          (⟪point b r, z⟫_ℂ - ⟪w, point b r⟫_ℂ - (‖point b r‖ : ℂ)^2 / 2))) := by
  have he : ⟪point b r, point b r⟫_ℂ = (‖point b r‖ : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  simp only [kernelTerm, multiplier, inner_sub_right, he]
  rw [mul_mul_mul_comm, ← Complex.exp_add, mul_mul_mul_comm ((q : ℂ)^n), ← Complex.exp_add,
    mul_comm (chi q B r)]
  congr 2
  ring

/-- The Fourier expression for the kernel in the manuscript. -/
theorem kernel_eq (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) :
    kernel n q b B z w =
      (q : ℂ)^n * Complex.exp (π * (q : ℂ) * ⟪w, z⟫_ℂ) *
      ∑' r, chi q B r * Complex.exp (π * (q : ℂ) *
        (⟪point b r, z⟫_ℂ - ⟪w, point b r⟫_ℂ - (‖point b r‖ : ℂ)^2 / 2)) := by
  rw [kernel, ← tsum_mul_left]
  exact tsum_congr (kernelTerm_eq n q b B z w)

theorem kernelTerm_translate (n q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (z w : E) (r s : ι → ℤ) :
    kernelTerm n q b B (z + point b s) w (r+s) =
      multiplier q b B s z * kernelTerm n q b B z w r := by
  rw [kernelTerm, point_add, add_sub_add_right_eq_sub, multiplier_add q hB, sub_add_cancel,
    kernelTerm]
  ring

theorem kernel_translate (n q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (z w : E) (s : ι → ℤ) :
    kernel n q b B (z + point b s) w = multiplier q b B s z * kernel n q b B z w := by
  rw [kernel, ← (Equiv.addRight s).tsum_eq, kernel, ← tsum_mul_left]
  exact tsum_congr fun r => kernelTerm_translate n q hB z w r s

theorem kernelTerm_hermitian (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) (r : ι → ℤ) :
    conj (kernelTerm n q b B w z (-r)) = kernelTerm n q b B z w r := by
  simp only [kernelTerm_eq, point_neg, chi_neg, inner_neg_left, inner_neg_right, norm_neg,
    map_mul, map_sub, map_neg, map_div₀, map_pow, map_ofNat, map_natCast, conj_chi,
    ← Complex.exp_conj, Complex.conj_ofReal, inner_conj_symm]
  ring_nf

theorem kernel_hermitian (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) :
    conj (kernel n q b B w z) = kernel n q b B z w := by
  rw [kernel, ← (Equiv.neg (ι → ℤ)).tsum_eq, Complex.conj_tsum, kernel]
  exact tsum_congr (kernelTerm_hermitian n q b B z w)

/-- Completing the square gives the absolute Gaussian majorant with
exact equality, including the prefactor at arbitrary z and w. -/
theorem norm_kernelTerm (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z w : E) (r : ι → ℤ) :
    ‖kernelTerm n q b B z w r‖ =
      ((q : ℝ)^n * Real.exp (π*q/2 * (‖z‖^2 + ‖w‖^2))) *
        Real.exp (-(π*q/2) * ‖z - w - point b r‖^2) := by
  have he : ‖z - w - point b r‖^2 =
      ‖z‖^2 - 2 * (⟪w, z⟫_ℂ).re + ‖w‖^2 -
        2 * ((⟪point b r, z⟫_ℂ).re - (⟪w, point b r⟫_ℂ).re) + ‖point b r‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_sub_left,
      inner_re_symm (𝕜 := ℂ) z w, map_sub, inner_re_symm (𝕜 := ℂ) z (point b r)]
    rfl
  simp only [kernelTerm_eq, norm_mul, norm_pow, Complex.norm_natCast, norm_chi, one_mul,
    Complex.norm_exp, he, mul_assoc, ← Real.exp_add]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

def diagonalTerm (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z : E) (r : ι → ℤ) : ℂ :=
  chi q B r *
    Complex.exp (-π * (q : ℂ) * (‖point b r‖ : ℂ)^2 / 2) *
    Complex.exp (2 * π * Complex.I * q * (⟪point b r, z⟫_ℂ).im)

/-- Gaussian-weighted diagonal of the kernel in Fourier form. -/
theorem weighted_diagonal (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z : E) :
    Complex.exp (-π * (q : ℂ) * (‖z‖ : ℂ)^2) * kernel n q b B z z =
      (q : ℂ)^n * ∑' r, diagonalTerm q b B z r := by
  unfold diagonalTerm
  have he : ⟪z, z⟫_ℂ = (‖z‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [kernel_eq, he, ← mul_assoc, mul_left_comm, ← Complex.exp_add]
  rw [show -π * (q : ℂ) * (‖z‖ : ℂ)^2 + π * (q : ℂ) * (‖z‖ : ℂ)^2 = 0 by ring,
    Complex.exp_zero, mul_one]
  congr 1
  refine tsum_congr fun r => ?_
  rw [mul_assoc (chi q B r), ← Complex.exp_add, ← inner_conj_symm (𝕜 := ℂ) z (point b r),
    Complex.sub_conj]
  push_cast
  congr 2
  ring

omit [LinearOrder ι] in
theorem point_separated {b : ι → E} {μ : ℝ}
    (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) (r s : ι → ℤ) (hrs : r ≠ s) :
    √μ ≤ dist (point b r) (point b s) := by
  rw [dist_eq_norm, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  simpa only [sub_eq_add_neg, point_add, point_neg] using hmin (r-s) (sub_ne_zero.mpr hrs)

/-- The series for the off-diagonal kernel is absolutely convergent at
every pair of arguments for positive degree and positive squared minimum. -/
theorem summable_kernelTerm [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) {q : ℕ} (hq : 0 < q) {b : ι → E} (B : ι → ι → ℤ)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) (z w : E) :
    Summable (kernelTerm n q b B z w) := by
  have hs := PolarizedGaussian.summable_shift (Real.sqrt_pos.mpr hμ)
    (point_separated hmin) (by positivity : 0 < π*(q : ℝ)/2) (z-w)
  apply Summable.of_norm
  simp_rw [norm_kernelTerm]
  exact hs.mul_left _

theorem norm_diagonalTerm (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z : E) (r : ι → ℤ) :
    ‖diagonalTerm q b B z r‖ = Real.exp (-(π*q/2) * ‖point b r‖^2) := by
  simp [diagonalTerm, norm_chi, Complex.norm_exp, Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem re_diagonalTerm (q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z : E) (r : ι → ℤ) :
    (diagonalTerm q b B z r).re = (chi q B r).re *
      Real.exp (-(π*q/2) * ‖point b r‖^2) * Real.cos (2*π*q*(⟪point b r, z⟫_ℂ).im) := by
  have hc : (chi q B r).im = 0 := by
    have h := congrArg Complex.im (conj_chi q B r)
    rw [Complex.conj_im] at h
    linarith
  simp [diagonalTerm, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, hc, pow_two]
  ring_nf
  simp

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem summable_diagonalTerm {q : ℕ} (hq : 0 < q) {b : ι → E}
    (B : ι → ι → ℤ) {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) (z : E) :
    Summable (diagonalTerm q b B z) := by
  apply Summable.of_norm
  simp_rw [norm_diagonalTerm]
  simpa only [pow_zero, one_mul] using PolarizedGaussian.summable_weight
    (Real.sqrt_pos.mpr hμ) (point_separated hmin) (by positivity : 0 < π*(q : ℝ)/2) 0

/-- The normalized real diagonal of the proposed reproducing kernel. -/
def normalizedDiagonal (n q : ℕ) (b : ι → E) (B : ι → ι → ℤ) (z : E) : ℝ :=
  (Complex.exp (-π * (q : ℂ) * (‖z‖ : ℂ)^2) * kernel n q b B z z).re / (q : ℝ)^n

theorem normalizedDiagonal_eq (n : ℕ) {q : ℕ} (hq : 0 < q) {b : ι → E}
    (B : ι → ι → ℤ) {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2) (z : E) :
    normalizedDiagonal n q b B z = ∑' r, (chi q B r).re *
      Real.exp (-(π*q/2) * ‖point b r‖^2) * Real.cos (2*π*q*(⟪point b r, z⟫_ℂ).im) := by
  rw [normalizedDiagonal, weighted_diagonal, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_tsum (summable_diagonalTerm hq B hμ hmin z)]
  simp_rw [re_diagonalTerm]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normalizedDiagonal_periodic (n q : ℕ) {b : ι → E} {B : ι → ι → ℤ}
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) (s : ι → ℤ) :
    Function.Periodic (normalizedDiagonal n q b B) (point b s) := by
  intro z
  have he : kernel n q b B (z + point b s) (z + point b s) =
      (‖multiplier q b B s z‖ : ℂ)^2 * kernel n q b B z z := by
    rw [kernel_translate n q hB, ← kernel_hermitian n q b B z (z + point b s),
      kernel_translate n q hB, map_mul, kernel_hermitian, ← mul_assoc, Complex.mul_conj']
  rw [normalizedDiagonal, normalizedDiagonal, he, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    norm_multiplier,
    Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 4
  ring

/-- The restriction of the cosine series to each real line is the zeroth
signed Gaussian moment. -/
theorem line_eq_moment (n : ℕ) {q : ℕ} (hq : 0 < q) {b : ι → E}
    (B : ι → ι → ℤ) {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ r, r ≠ 0 → μ ≤ ‖point b r‖^2)
    (z v : E) (t : ℝ) :
    normalizedDiagonal n q b B (z + (t : ℂ) • v) =
      PolarizedGaussian.moment (point b) q 0 (fun r => (chi q B r).re)
        (fun r => (⟪point b r, z⟫_ℂ).im) (fun r => (⟪point b r, v⟫_ℂ).im) t := by
  rw [normalizedDiagonal_eq n hq B hμ hmin, PolarizedGaussian.moment]
  refine tsum_congr fun r => ?_
  rw [inner_add_right, inner_smul_right]
  simp [PolarizedGaussian.mode, Complex.mul_im]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem weighted_diagonal_re (n : ℕ) {q : ℕ} (hq : 0 < q) (b : ι → E)
    (B : ι → ι → ℤ) (z : E) :
    Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * (kernel n q b B z z).re = (q : ℝ)^n * normalizedDiagonal n q b B z := by
  have hq' : (q : ℝ)^n ≠ 0 := by positivity
  have hexp : Complex.exp (-π * (q : ℂ) * (‖z‖ : ℂ)^2) =
      (Real.exp (-π * (q : ℝ) * ‖z‖^2) : ℂ) := by rw [Complex.ofReal_exp]; push_cast; rfl
  rw [normalizedDiagonal, hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_div_cancel₀ _ hq']

end

end SedenionicHopf.PolarizedKernel
