import SedenionicHopf.FourierMargin
import SedenionicHopf.PolarizationScale

/-!
# Growing separation at the Fourier interaction radius

For a prefactor of degree k the shift in the exponent is chosen so that
the square-completion penalty is at least (k + n + 4) log Q. The extra
power of Q absorbs the fixed coefficient after passing from the square
root of the projector overlap to the overlap itself.
-/

namespace SedenionicHopf.FourierSeparation

open Filter PolarizationScale FourierMargin

noncomputable section

private theorem shift_upper {M : ℝ} (hM : 0 < M) :
    ∀ᶠ Q : ℝ in atTop, 1 ≤ Q ∧ 1 ≤ Real.log Q ∧ M * Real.sqrt (Q * Real.log Q) ≤ Q := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.isLittleO_log_id_atTop.def (by positivity : 0 < (M ^ 2)⁻¹)] with Q hQ hlog h
  have hQ0 : 0 < Q := by linarith
  have hlog0 : 0 < Real.log Q := by linarith
  rw [id_eq, Real.norm_of_nonneg hQ0.le, Real.norm_of_nonneg hlog0.le] at h
  have hu := mul_le_mul_of_nonneg_left h (sq_nonneg M)
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hM.ne')] at hu
  refine ⟨hQ, hlog, le_of_sq_le_sq ?_ hQ0.le⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = (M ^ 2 * Real.log Q) * Q := by ring
    _ ≤ Q ^ 2 := by rw [pow_two Q]; exact mul_le_mul_of_nonneg_right hu hQ0.le

private theorem penalty_lower {B Q A : ℝ} (hB : 0 < B) (hQ : 0 < Q)
    (hlog : 0 ≤ Real.log Q) (N : ℕ)
    (hgap : Real.sqrt (4 * (B + 1) * N) * Real.sqrt (Q * Real.log Q) ≤ A - (B * Q + 1))
    (hupper : A ≤ (B + 1) * Q) {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ radius B Q) :
    (N : ℝ) * Real.log Q ≤ penalty A r := by
  let D := B * Q + 1
  have hD : 0 < D := by unfold D; positivity
  have hDA : D ≤ A := sub_nonneg.mp ((by positivity : 0 ≤ Real.sqrt (4 * (B + 1) * N) *
    Real.sqrt (Q * Real.log Q)).trans hgap)
  have hA : 0 < A := hD.trans_le hDA
  have hrD : Real.sqrt (Real.pi / 2) * r ≤ Real.sqrt D := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ Real.pi / 2 * radius B Q ^ 2 := by gcongr
      _ = D := by
        rw [radius_sq hB hQ]
        unfold D
        have := Real.pi_pos
        field_simp
        ring
  have hsum : (Real.sqrt A + Real.sqrt D) ^ 2 ≤ 4 * (B + 1) * Q := by
    have h : Real.sqrt A + Real.sqrt D ≤ 2 * Real.sqrt A := by
      linarith [Real.sqrt_le_sqrt hDA]
    calc
      _ ≤ (2 * Real.sqrt A) ^ 2 := pow_le_pow_left₀ (by positivity) h _
      _ = 4 * A := by rw [mul_pow, Real.sq_sqrt hA.le]; ring
      _ ≤ _ := by linarith
  have hdiff : (Real.sqrt A - Real.sqrt D) ^ 2 ≤ penalty A r := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hDA)) (by linarith) _
  apply (mul_le_mul_right (by positivity : 0 < 4 * (B + 1) * Q)).mp
  calc
    _ = (Real.sqrt (4 * (B + 1) * N) * Real.sqrt (Q * Real.log Q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    _ ≤ (A - D) ^ 2 := pow_le_pow_left₀ (by positivity) hgap _
    _ = (Real.sqrt A - Real.sqrt D) ^ 2 * (Real.sqrt A + Real.sqrt D) ^ 2 := by
      rw [← mul_pow, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt hA.le, Real.sq_sqrt hD.le]
    _ ≤ _ := mul_le_mul hdiff hsum (sq_nonneg _) (by unfold penalty; positivity)

private theorem small_tail (n k : ℕ) {Q C p : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hlarge : 4 * cost C ≤ Q) (hp : ((k + (n + 3) + 1 : ℕ) : ℝ) * Real.log Q ≤ p) :
    4 * (cost (C * Q ^ k) * Real.exp (-p)) ≤ (Q ^ (n + 3))⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  have hc : cost (C * Q ^ k) ≤ cost C * Q ^ k := by
    unfold cost edge
    rw [mul_assoc _ _ (Q ^ k), mul_assoc _ _ (Q ^ k), add_mul (1 : ℝ) C (Q ^ k), one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (one_le_pow₀ hQ) _) (by positivity)) (by positivity)
  have he : Real.exp (-p) ≤ (Q ^ (k + (n + 3) + 1))⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    simpa only [Real.exp_nat_mul, Real.exp_log hQ0] using Real.exp_le_exp.mpr hp
  have hp0 : 0 ≤ cost C := hC.trans (cost_ge hC)
  calc
    _ ≤ 4 * (cost C * Q ^ k * (Q ^ (k + (n + 3) + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc he (Real.exp_pos _).le (by positivity))
        (by norm_num)
    _ = (4 * cost C / Q) * (Q ^ (n + 3))⁻¹ := by
      rw [pow_succ, pow_add]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hQ0).mpr hlarge)

private theorem square_root_error {s g e : ℝ} (hs : s ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (he : 0 ≤ e) (h : Real.sqrt s ≤ (1 + e) * g + e) :
    s ≤ g ^ 2 + 4 * e := by
  have hs' : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs
  have hd : Real.sqrt s - g ≤ 2 * e := by
    linarith [mul_le_of_le_one_right he hg1]
  have hp : (Real.sqrt s + g) * (Real.sqrt s - g) ≤ 2 * (2 * e) :=
    mul_le_mul_of_nonneg_left hd (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  by_cases h0 : 0 ≤ s
  · rw [← sq_sub_sq, Real.sq_sqrt h0] at hp
    linarith
  · exact (not_le.mp h0).le.trans (by positivity)

/-- Explicit coefficient of the sublinear correction for a degree-k prefactor. -/
def shift (n k : ℕ) (B : ℝ) : ℝ :=
  1 + Real.sqrt (4 * (B + 1) * ((k + (n + 3) + 1 : ℕ) : ℝ))

theorem shift_pos (n k : ℕ) (B : ℝ) : 0 < shift n k B :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

/-- One fixed M works for all large Q and all separations up to the interaction
radius. The overlap error is bounded by the literal reciprocal power in the
finite-radius Fourier margin. -/
theorem eventually_overlap (n k : ℕ) {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∀ᶠ Q : ℝ in atTop,
      let A := B * Q + shift n k B * Real.sqrt (Q * Real.log Q)
      B * Q + 1 ≤ A ∧ A ≤ (B + 1) * Q ∧ radius B Q ≤ Real.sqrt (2 * A / Real.pi) ∧
      ∀ r s : ℝ, 0 ≤ r → r ≤ radius B Q → s ≤ 1 →
        Real.sqrt s ≤ (1 + cost (C * Q ^ k) * Real.exp (-A)) *
          Real.exp (-Real.pi * r ^ 2 / 2) + cost (C * Q ^ k) * Real.exp (-penalty A r) →
        s ≤ Real.exp (-Real.pi * r ^ 2) + (Q ^ (n + 3))⁻¹ := by
  let N := k + (n + 3) + 1
  let M := 1 + Real.sqrt (4 * (B + 1) * N)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [shift_upper hM, eventually_ge_atTop (4 * cost C)] with Q hshift hlarge
  obtain ⟨hQ, hL, hupper⟩ := hshift
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < Real.log Q := by linarith
  let A := B * Q + M * Real.sqrt (Q * Real.log Q)
  have hroot : 1 ≤ Real.sqrt (Q * Real.log Q) :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; exact one_le_mul_of_one_le_of_one_le hQ hL)
  have hgap : Real.sqrt (4 * (B + 1) * N) * Real.sqrt (Q * Real.log Q) ≤ A - (B * Q + 1) := by
    unfold A M
    linarith
  have hlo : B * Q + 1 ≤ A := sub_nonneg.mp (le_trans (by positivity) hgap)
  have hhi : A ≤ (B + 1) * Q := by unfold A; linarith
  have hR : radius B Q ≤ Real.sqrt (2 * A / Real.pi) := by
    unfold radius
    apply Real.sqrt_le_sqrt
    gcongr
  refine ⟨hlo, hhi, hR, ?_⟩
  intro r s hr hrR hs hub
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hlo
  have hpen := penalty_lower hB hQ0 hL0.le N hgap hhi hr hrR
  have hsmall := small_tail n k hQ hC hlarge hpen
  have he : 0 ≤ cost (C * Q ^ k) := (by positivity : 0 ≤ C * Q ^ k).trans (cost_ge (by positivity))
  have hfirst : cost (C * Q ^ k) * Real.exp (-A) ≤
      cost (C * Q ^ k) * Real.exp (-penalty A r) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (penalty_le ha.le hr (hrR.trans hR)))) he
  have hg : Real.exp (-Real.pi * r ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := Real.pi_pos; nlinarith [mul_nonneg this.le (sq_nonneg r)])
  have hsq : Real.exp (-Real.pi * r ^ 2 / 2) ^ 2 = Real.exp (-Real.pi * r ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hsq]
  refine le_trans (square_root_error hs (Real.exp_pos _).le hg
    (mul_nonneg he (Real.exp_pos _).le) ?_) (add_le_add_left hsmall _)
  exact hub.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hfirst _) (Real.exp_pos _).le) _)

end
end SedenionicHopf.FourierSeparation
