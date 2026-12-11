import SedenionicHopf.SliceBands
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Radial and transverse coordinates for Theorem 20.19

Rescale just the radial line inside the original real inner product
space. No choice of a basis in its orthogonal complement is needed.
-/

namespace SedenionicHopf.HopfCapChart

open EuclideanWirtinger Metric
open scoped Real RealInnerProductSpace ContDiff

noncomputable section

variable {n : ℕ} {R r M : ℝ} {θ ξ : Source n}

def cap (R r M : ℝ) (θ : Source n) : Set (Source n) :=
  {ξ | |⟪ξ,θ⟫ - r| ≤ M / R ∧ ‖ξ - ⟪ξ,θ⟫ • θ‖ ≤ M}

def transverse (θ ξ : Source n) := ξ - ⟪ξ,θ⟫ • θ

def coords (R r : ℝ) (θ ξ : Source n) :=
  (R * (⟪ξ,θ⟫ - r)) • θ + transverse θ ξ

def point (R r : ℝ) (θ y : Source n) :=
  (r + ⟪y,θ⟫ / R) • θ + transverse θ y

/-- Bounds of order zero through N in the normalized frequency variable. -/
def Regular (N : ℕ) (R r M A : ℝ) (θ : Source n) (m : Source n → ℂ) : Prop :=
  ContDiff ℝ ∞ m ∧ (∀ ξ, m ξ ≠ 0 → ξ ∈ cap R r M θ) ∧
    ∀ k : ℕ, k ≤ N → ∀ y : Source n, ‖iteratedFDeriv ℝ k (m ∘ point R r θ) y‖ ≤ A

theorem displacement (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (hc : ξ ∈ cap R r M θ) :
    ‖ξ - r • θ‖ ≤ 2*M := by
  have hm : 0 ≤ M := (norm_nonneg _).trans hc.2
  have he : ξ - r • θ = (⟪ξ,θ⟫ - r) • θ + (ξ - ⟪ξ,θ⟫ • θ) := by rw [sub_smul]; abel
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hc.2)
  rw [norm_smul,Real.norm_eq_abs,hθ,mul_one]
  exact hc.1.trans (div_le_self hm hR)

theorem transverse_sq (hθ : ‖θ‖ = 1) (y : Source n) :
    ‖transverse θ y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y,θ⟫ ^ 2 := by
  rw [transverse,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hθ,mul_one,sq_abs,
    real_inner_smul_right]
  ring

theorem transverse_bound (hθ : ‖θ‖ = 1) (y : Source n) :
    ‖transverse θ y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [transverse_sq hθ]
  exact sub_le_self _ (sq_nonneg _)

private theorem inner_decompose (hθ : ‖θ‖ = 1) (t : ℝ) (y : Source n) :
    ⟪t • θ + transverse θ y, θ⟫ = t := by
  simp only [transverse,inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hθ,one_pow,mul_one,sub_self,add_zero]

private theorem proj (hθ : ‖θ‖ = 1) (t : ℝ) (y : Source n) :
    transverse θ (t • θ + transverse θ y) = transverse θ y := by
  rw [transverse θ (_ + _),inner_decompose hθ,add_sub_cancel_left]

theorem coords_point (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (y : Source n) :
    coords R r θ (point R r θ y) = y := by
  rw [coords,point,inner_decompose hθ,proj hθ,add_sub_cancel_left,mul_div_cancel₀ _ hR.ne',
    transverse,add_sub_cancel]

theorem point_coords (hR : 0 < R) (hθ : ‖θ‖ = 1) (r : ℝ) (ξ : Source n) :
    point R r θ (coords R r θ ξ) = ξ := by
  rw [point,coords,inner_decompose hθ,proj hθ,mul_div_cancel_left₀ _ hR.ne',add_sub_cancel,
    transverse,add_sub_cancel]

theorem norm_point (R r : ℝ) (hθ : ‖θ‖ = 1) (y : Source n) :
    ‖point R r θ y‖ ^ 2 = (r + ⟪y,θ⟫ / R) ^ 2 + (‖y‖ ^ 2 - ⟪y,θ⟫ ^ 2) := by
  have h := transverse_sq hθ (point R r θ y)
  rw [point,proj hθ,inner_decompose hθ,transverse_sq hθ] at h
  unfold point
  linarith only [h]

theorem coords_le (hR : 0 < R) (hθ : ‖θ‖ = 1) (hξ : ξ ∈ cap R r M θ) :
    ‖coords R r θ ξ‖ ≤ 2*M := by
  rw [coords,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hξ.2)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hR,hθ,mul_one]
  exact (le_div_iff₀' hR).mp hξ.1

theorem mem_of_coords (hR : 0 < R) (hθ : ‖θ‖ = 1) (h : ‖coords R r θ ξ‖ ≤ M) :
    ξ ∈ cap R r M θ := by
  have ht := (transverse_bound hθ _).trans h
  have hr := abs_real_inner_le_norm (coords R r θ ξ) θ
  rw [coords,proj hθ] at ht
  rw [hθ,mul_one] at hr
  have hr' := hr.trans h
  rw [coords,inner_decompose hθ,abs_mul,abs_of_pos hR] at hr'
  exact ⟨(le_div_iff₀' hR).mpr hr',ht⟩

end
end SedenionicHopf.HopfCapChart
