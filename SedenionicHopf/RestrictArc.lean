import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation on a thick circular arc

A quadratic chord estimate for the upper semicircle gives the gain in the
translated exterior inclusion of the planar restriction argument. This
estimate remains valid when a chord endpoint lies on the horizontal axis.
-/

namespace SedenionicHopf.RestrictArc

noncomputable section

/-- Upper part of the enlarged annulus, in one of four signed coordinate charts. -/
def arc (R l j : ℝ) : Set (ℝ × ℝ) :=
  {x | j - 10 ≤ R ^ 2 - (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 ∧
    R ^ 2 - (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 ≤ j + 11 ∧ R / 3 ≤ x.2}

def exterior (R l L : ℝ) : Set (ℝ × ℝ) :=
  {x | R ^ 2 + L < (x.1 ^ 2 + x.2 ^ 2) / l ^ 2}

/-- Horizontal grid step. -/
def spacing (j L : ℝ) : ℝ := 100 * Real.sqrt (1 + j + L)

private def height (R j L : ℝ) : ℝ := 24 * (1 + j + L) / R
private def graph (D u : ℝ) : ℝ := Real.sqrt (D - u ^ 2)

/-- Points to the left of the sample, including the full half-plane
to the left of the circle and a strip below its upper graph. -/
def G (R l j L : ℝ) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 + spacing j L ≤ x.1 ∧
    (z.1 ^ 2 ≤ l ^ 2 * (R ^ 2 + L) →
      graph (l ^ 2 * (R ^ 2 + L)) z.1 ≤ z.2 + height R j L)}

variable {R l j L u v : ℝ} {x y : ℝ × ℝ}

theorem spacing_pos (hj : 0 ≤ j) (hL : 20 ≤ L) : 0 < spacing j L := by
  have : 0 < L := by linarith
  unfold spacing
  positivity

/-- Four charts cover the enlarged annulus, including its inner edge. -/
theorem cover (hR : 10 ≤ R) (hl : 1 ≤ l) (hj' : j ≤ R ^ 2 / 2)
    (ha : R ^ 2 - (u ^ 2 + v ^ 2) / l ^ 2 ≤ j + 11) :
    R / 3 ≤ v ∨ R / 3 ≤ -v ∨ R / 3 ≤ u ∨ R / 3 ≤ -u := by
  by_contra! h
  have h₁ : (u ^ 2 + v ^ 2) / l ^ 2 ≤ u ^ 2 + v ^ 2 :=
    div_le_self (by positivity) (one_le_pow₀ hl)
  have h₂ := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2.1)
  have h₃ := mul_pos (sub_pos.mpr h.2.2.1) (sub_pos.mpr h.2.2.2)
  have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hR 2
  linarith only [h₁, h₂, h₃, h₄, hj', ha]

private theorem vertical_one (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : x ∈ arc R l j) (hy : y ∈ arc R l j) (hxy : x.1 = y.1) :
    x.2 - y.2 < 200 / R := by
  have hRp : 0 < R := by linarith
  have hlp : 0 < l := by linarith
  have hd : (x.2 ^ 2 - y.2 ^ 2) / l ^ 2 ≤ 21 := by
    have h := hx.1
    rw [hxy] at h
    rw [show x.2 ^ 2 - y.2 ^ 2 = (y.1 ^ 2 + x.2 ^ 2) - (y.1 ^ 2 + y.2 ^ 2) by ring,
      sub_div]
    linarith only [h, hy.2.1]
  have he := (div_le_iff₀ (pow_pos hlp 2)).mp hd
  by_cases h : x.2 ≤ y.2
  · exact lt_of_le_of_lt (sub_nonpos.mpr h) (by positivity)
  rw [lt_div_iff₀ hRp]
  have ha : 2 * R / 3 ≤ x.2 + y.2 := by linarith only [hx.2.2, hy.2.2]
  have hb := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (le_of_not_ge h))
  linarith only [hb, he, pow_le_pow_left₀ hlp.le hl' 2]

/-- A vertical grid step of 200/R allows at most one sample per column. -/
theorem vertical (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hx : x ∈ arc R l j) (hy : y ∈ arc R l j) (hxy : x.1 = y.1) :
    |x.2 - y.2| < 200 / R := by
  rw [abs_lt, neg_lt, neg_sub]
  exact ⟨vertical_one hR hl hl' hy hx hxy.symm, vertical_one hR hl hl' hx hy hxy⟩

private theorem graph_sq {D t : ℝ} (ht : t ^ 2 ≤ D) :
    graph D t ^ 2 = D - t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr ht)

/-- The tangent inequality with its quadratic remainder, without division
by a graph height. -/
private theorem tangent {D t a : ℝ} (ht : t ^ 2 ≤ D) (ha : a ^ 2 ≤ D) :
    2 * t * (a - t) + (a - t) ^ 2 ≤
      2 * graph D t * (graph D t - graph D a) := by
  linarith only [graph_sq ht, graph_sq ha, sq_nonneg (graph D t - graph D a)]

private theorem between {a b t D : ℝ} (ha : a ^ 2 ≤ D) (hb : b ^ 2 ≤ D)
    (hat : a ≤ t) (htb : t ≤ b) : t ^ 2 ≤ D := by
  rcases le_total 0 t with h | h
  · exact (pow_le_pow_left₀ h htb 2).trans hb
  · linarith only [ha, mul_nonneg (sub_nonneg.mpr hat) (show 0 ≤ -a - t by linarith)]

/-- Gap between the upper semicircle and its chord, scaled by the
length of the horizontal projection. -/
private theorem chord {D a b t : ℝ} (hD : D ≤ (3 * R) ^ 2)
    (hR : 0 < R) (ha : a ^ 2 ≤ D) (hb : b ^ 2 ≤ D) (hat : a < t) (htb : t < b) :
    (b - a) * ((t - a) * (b - t)) ≤
    6 * R * ((b - a) * graph D t - (b - t) * graph D a - (t - a) * graph D b) := by
  have ht := between ha hb hat.le htb.le
  have hg : graph D t ≤ 3 * R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (sub_le_self D (sq_nonneg t)).trans hD⟩
  have h₁ := mul_le_mul_of_nonneg_left (tangent ht ha) (sub_nonneg.mpr htb.le)
  have h₂ := mul_le_mul_of_nonneg_left (tangent ht hb) (sub_nonneg.mpr hat.le)
  let J := (b - a) * graph D t - (b - t) * graph D a - (t - a) * graph D b
  have h₃ : (b - a) * ((t - a) * (b - t)) ≤ 2 * graph D t * J := by
    unfold J
    linarith only [h₁, h₂]
  have h₄ : 0 < (b - a) * ((t - a) * (b - t)) :=
    mul_pos (sub_pos.mpr (hat.trans htb)) (mul_pos (sub_pos.mpr hat) (sub_pos.mpr htb))
  have hJ : 0 < J := pos_of_mul_pos_right (h₄.trans_le h₃)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hg]) hJ.le)

/-- The two interior samples are symmetric about the midpoint of the chord. -/
private theorem gain {D a b t s k : ℝ} (hD : D ≤ (3 * R) ^ 2)
    (hR : 0 < R) (ha : a ^ 2 ≤ D) (hb : b ^ 2 ≤ D)
    (hk : 0 < k) (hat : a + k ≤ t) (htb : t + k ≤ b) (hs : s = b - t + a) :
    k ^ 2 ≤ 3 * R * (graph D t + graph D s - graph D a - graph D b) := by
  have ht₁ : a < t := by linarith only [hat, hk]
  have ht₂ : t < b := by linarith only [htb, hk]
  have h₁ := chord hD hR ha hb ht₁ ht₂
  have h₂ := chord hD hR ha hb (show a < s by linarith only [hs, ht₂])
    (show s < b by linarith only [hs, ht₁])
  have h₃ : k ^ 2 ≤ (t - a) * (b - t) := by
    rw [sq]
    exact mul_le_mul (by linarith only [hat]) (by linarith only [htb]) hk.le (sub_nonneg.mpr ht₁.le)
  refine h₃.trans (le_of_mul_le_mul_left ?_ (sub_pos.mpr (ht₁.trans ht₂)))
  rw [hs] at h₂ ⊢
  linarith only [h₁, h₂]

private theorem arc_estimates (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (hL : 20 ≤ L) (hx : x ∈ arc R l j) :
    x.1 ^ 2 ≤ l ^ 2 * (R ^ 2 + L) ∧
    x.2 ≤ graph (l ^ 2 * (R ^ 2 + L)) x.1 ∧
    graph (l ^ 2 * (R ^ 2 + L)) x.1 ≤ x.2 + height R j L := by
  have hRp : 0 < R := by linarith
  have hlp : 0 < l := by linarith
  have hc : (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 ≤ R ^ 2 + L := by linarith only [hx.1, hL, hj]
  have hd := (div_le_iff₀ (pow_pos hlp 2)).mp hc
  rw [mul_comm] at hd
  have hu : x.1 ^ 2 ≤ l ^ 2 * (R ^ 2 + L) := by linarith only [hd, sq_nonneg x.2]
  let D := l ^ 2 * (R ^ 2 + L)
  have hv : x.2 ≤ graph D x.1 :=
    Real.le_sqrt_of_sq_le (by unfold D; linarith only [hd])
  refine ⟨hu, hv, ?_⟩
  have hc' : R ^ 2 - (j + 11) ≤ (x.1 ^ 2 + x.2 ^ 2) / l ^ 2 := by
    linarith only [hx.2.1]
  have hd' := (le_div_iff₀ (pow_pos hlp 2)).mp hc'
  have hb : l ^ 2 * (j + L + 11) ≤ 4 * (j + L + 11) :=
    mul_le_mul_of_nonneg_right (by linarith only [pow_le_pow_left₀ hlp.le hl' 2])
      (by linarith only [hj, hL])
  have he : graph D x.1 ^ 2 - x.2 ^ 2 ≤ 8 * (1 + j + L) := by
    unfold D
    linarith only [graph_sq hu, hd', hb, hj, hL]
  have hf : R / 3 ≤ graph D x.1 + x.2 := hx.2.2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hbound : graph D x.1 - x.2 ≤ height R j L := by
    rw [height, le_div_iff₀ hRp]
    linarith only [he, mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hv)]
  exact sub_le_iff_le_add'.mp hbound

private theorem gain_threshold (hR : 0 < R) (hj : 0 ≤ j) (hL : 20 ≤ L) :
    3 * R * (2 * height R j L) < spacing j L ^ 2 := by
  rw [spacing, mul_pow, Real.sq_sqrt (by linarith only [hj,hL] : 0 ≤ 1 + j + L)]
  rw [height, show 3 * R * (2 * (24 * (1 + j + L) / R)) = 144 * (1 + j + L) by
    field_simp
    ring]
  linarith only [hj, hL]

/-- Both projection chains and the strict exterior condition for a pair of
consecutive samples. No assumption on the upper index bound is needed here. -/
theorem inclusions (hR : 10 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ 2)
    (hj : 0 ≤ j) (_hj' : j ≤ R ^ 2 / 2) (hL : 20 ≤ L) (hL' : L ≤ R ^ 2 / 4)
    (hx : x ∈ arc R l j) (hy : y ∈ arc R l j) (hxy : x.1 + spacing j L ≤ y.1) :
    x ∈ G R l j L y ∧ G R l j L x ⊆ G R l j L y ∧
    ∀ z ∈ G R l j L y, z - y + x ∈ G R l j L x ∩ exterior R l L := by
  have hRp : 0 < R := by linarith
  have hlp : 0 < l := by linarith
  have hk := spacing_pos hj hL
  obtain ⟨_, _, hxg⟩ := arc_estimates hR hl hl' hj hL hx
  obtain ⟨hyu, hyv, _⟩ := arc_estimates hR hl hl' hj hL hy
  refine ⟨⟨hxy, fun _ => hxg⟩, fun z hz => ⟨hz.1.trans ?_, hz.2⟩, ?_⟩
  · linarith only [hk, hxy]
  intro z hz
  let D := l ^ 2 * (R ^ 2 + L)
  let w := z - y + x
  have hw : w.1 + spacing j L ≤ x.1 := by
    change z.1 - y.1 + x.1 + spacing j L ≤ x.1
    linarith only [hz.1]
  have hwg (hu : w.1 ^ 2 ≤ D) : graph D w.1 < w.2 := by
    have hD : D ≤ (3 * R) ^ 2 := by
      have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlp.le hl' 2)
        (show 0 ≤ R ^ 2 + L by linarith only [sq_nonneg R, hL])
      unfold D
      linarith only [hc, hL', sq_nonneg R]
    have hs : z.1 = y.1 - x.1 + w.1 := by
      change z.1 = y.1 - x.1 + (z.1 - y.1 + x.1)
      ring
    have hgain := gain hD hRp hu hyu hk hw hxy hs
    have hgap := lt_of_mul_lt_mul_left ((gain_threshold hRp hj hL).trans_le hgain)
      (show 0 ≤ 3 * R by positivity)
    have hzu := between hu hyu (show w.1 ≤ z.1 by linarith only [hs, hk, hxy])
      (show z.1 ≤ y.1 by linarith only [hz.1, hk])
    have hzg := hz.2 hzu
    change graph D w.1 < z.2 - y.2 + x.2
    unfold D at *
    linarith only [hgap, hxg, hyv, hzg]
  refine ⟨⟨hw, ?_⟩, ?_⟩
  · have hH : 0 ≤ height R j L := div_nonneg (by linarith only [hj, hL]) hRp.le
    exact fun hu => (hwg hu).le.trans (le_add_of_nonneg_right hH)
  change R ^ 2 + L < (w.1 ^ 2 + w.2 ^ 2) / l ^ 2
  rw [lt_div_iff₀ (pow_pos hlp 2), mul_comm]
  change D < w.1 ^ 2 + w.2 ^ 2
  by_cases hu : w.1 ^ 2 ≤ D
  · have hg := pow_lt_pow_left₀ (hwg hu) (show 0 ≤ graph D w.1 from Real.sqrt_nonneg _)
      (by decide : 2 ≠ 0)
    linarith only [hg, graph_sq hu]
  · exact lt_add_of_lt_of_nonneg (lt_of_not_ge hu) (sq_nonneg _)

end
end SedenionicHopf.RestrictArc
