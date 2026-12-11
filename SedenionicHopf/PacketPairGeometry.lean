import SedenionicHopf.PacketChart
import SedenionicHopf.PacketPairScalar

/-!
# Pair sums within one angular sector

The sum of two points in the sector has large norm. In coordinates
adapted to this sum, either input is close to one of two fixed points.
All radii in these conclusions are uniform in the packet scale.
-/

namespace SedenionicHopf.PacketPairGeometry

open MeasureTheory Metric Filter EuclideanWirtinger BargmannInput GaussianCorrelationConsequences
  Packet
open scoped Real FourierTransform RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

def error (M : ℝ) : ℝ := 2*M^2 + 4*M

def radius (M : ℝ) : ℝ := 2*M + Real.sqrt (error M + 2*(error M)^2)

variable {R r M : ℝ} {x y θ φ : Source 1}

/-- Each packet lies close to its center and in a thin annulus. -/
theorem cap_bounds (hM : 0 ≤ M) (hR : 1 ≤ R) (hr : 0 ≤ r) (hr' : r ≤ 2*R)
    (hθ : ‖θ‖ = 1) (hx : x ∈ cap R r M θ) :
    ‖x - r • θ‖ ≤ 2*M ∧ |‖x‖^2 - r^2| ≤ error M := by
  obtain ⟨ha,hb⟩ := hx
  have ha' := ha.trans (div_le_self hM hR)
  have ha2 := sq_le_sq.mpr (ha'.trans (le_abs_self _))
  have hb2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [PacketChart.sq θ hθ, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one,
      (ComplexStructure.canonical 1).inner_self_J, mul_zero, sub_zero]
    linarith only [ha2,hb2,sq_nonneg M]
  · have haR := (le_div_iff₀ (show 0 < R by linarith)).mp ha
    have hd : |r*(⟪x,θ⟫ - r)| ≤ 2*M := by
      rw [abs_mul, abs_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_right hr' (abs_nonneg _)).trans (by linarith only [haR])
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    rw [PacketChart.sq θ hθ, error, abs_le]
    constructor <;> linarith only [ha2,hb2,hl,hu,sq_nonneg M,sq_nonneg ⟪x,J θ⟫,
      sq_nonneg (⟪x,θ⟫ - r)]

private theorem sum_norm (hr : 0 ≤ r) (hθ : ‖θ‖ = 1) (hs : ‖θ - φ‖ ≤ 1)
    (hx : ‖x - r • θ‖ ≤ 2*M) (hy : ‖y - r • φ‖ ≤ 2*M) :
    r ≤ ‖x + y‖ + 4*M := by
  have hd : ‖r • θ - r • φ‖ ≤ r := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hs
  have h2 : ‖r • θ + r • θ‖ = 2*r := by
    rw [← add_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr hr),
      hθ, mul_one, two_mul]
  have h3 : ‖r • θ + r • φ‖ ≤ ‖x + y‖ + 4*M := by
    calc
      _ = ‖(x+y) - ((x-r • θ)+(y-r • φ))‖ := by congr 1; abel
      _ ≤ _ := by
        linarith only [norm_sub_le (x+y) ((x-r • θ)+(y-r • φ)),
          norm_add_le (x-r • θ) (y-r • φ), hx, hy]
  have h4 := norm_add_le (r • θ + r • φ) (r • θ - r • φ)
  rw [show r • θ + r • φ + (r • θ - r • φ) = r • θ + r • θ by abel, h2] at h4
  linarith only [h3,h4,hd]

private theorem near {e : Source 1} {q v : ℝ} (he : ‖e‖ = 1)
    (h : (⟪x,e⟫-q/2)^2 + (⟪x,J e⟫-v)^2 ≤ error M + 2*(error M)^2)
    (hx : ‖x - r • θ‖ ≤ 2*M) :
    ‖r • θ - ((q/2) • e + v • J e)‖ ≤ radius M := by
  let z := (q/2) • e + v • J e
  have hd : ‖x-z‖ ≤ Real.sqrt (error M + 2*(error M)^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [PacketChart.sq e he]
    have ho : ⟪J e,e⟫ = 0 :=
      (real_inner_comm e _).trans ((ComplexStructure.canonical 1).inner_self_J e)
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ho, (ComplexStructure.canonical 1).inner_self_J,
      J.norm_map, he, one_pow, mul_one, mul_zero, add_zero, zero_add]
    exact h
  rw [norm_sub_rev] at hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ x z).trans (add_le_add hx hd)

/-- The centers depend on the sum frequency alone. Either ordering
of a pair gives this conclusion for its first index. -/
theorem centers (hM : 0 ≤ M) (hR : 1 ≤ R) (hr : 1+4*M ≤ r) (hr' : r ≤ 2*R)
    (ξ : Source 1) :
    ∃ z w : Source 1, ∀ {θ φ x y : Source 1}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖θ - φ‖ ≤ 1 →
      x ∈ cap R r M θ → y ∈ cap R r M φ → x + y = ξ →
      ‖r • θ - z‖ ≤ radius M ∨ ‖r • θ - w‖ ≤ radius M := by
  let q := ‖ξ‖
  let e := q⁻¹ • ξ
  let v := Real.sqrt (r^2 - q^2/4)
  refine ⟨(q/2) • e + v • J e, (q/2) • e + (-v) • J e, ?_⟩
  intro θ φ x y hθ hφ hs hx hy hxy
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨hx',h1⟩ := cap_bounds hM hR hr0 hr' hθ hx
  obtain ⟨hy',h2⟩ := cap_bounds hM hR hr0 hr' hφ hy
  have hq : 1 ≤ q := by
    have h := sum_norm hr0 hθ hs hx' hy'
    rw [hxy] at h
    change 1 ≤ ‖ξ‖
    linarith only [hr,h]
  have hq' : 0 < q := by linarith
  have he : ‖e‖ = 1 := by
    rw [show e = q⁻¹ • ξ by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hq')]
    exact inv_mul_cancel₀ hq'.ne'
  have hyx : y = q • e - x := by
    simp only [e, smul_smul, mul_inv_cancel₀ hq'.ne', one_smul, ← hxy, add_sub_cancel_left]
  rw [PacketChart.sq e he] at h1
  rw [hyx, PacketChart.sq e he, inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left, he, one_pow, mul_one,
    (ComplexStructure.canonical 1).inner_self_J, mul_zero, zero_sub, neg_sq] at h2
  rcases PacketPairScalar.positions hq h1 h2 with h | h
  · exact Or.inl (near he h hx')
  · exact Or.inr (near he h hx')

end
end SedenionicHopf.PacketPairGeometry
