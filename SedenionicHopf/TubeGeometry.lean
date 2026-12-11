import SedenionicHopf.Tube

/-!
# Chord distances, transverse projections and the Hopf offsets
-/

namespace SedenionicHopf.TubeGeometry

open EuclideanWirtinger Tube HopfCapChart
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {R H r l : ℝ} {θ φ : Source n}

theorem sub (θ x y : Source n) :
    transverse θ (x-y) = transverse θ x - transverse θ y := by
  simp only [transverse, inner_sub_left, sub_smul]
  abel

private theorem split (θ φ x : Source n) :
    transverse φ x = ⟪x,θ⟫ • transverse φ θ + transverse φ (transverse θ x) := by
  simp only [transverse, inner_sub_left, real_inner_smul_left]
  module

theorem angle (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (x : Source n) :
    |⟪x,θ⟫| * ‖θ-φ‖ ≤ 2 * (‖transverse φ x‖ + ‖transverse θ x‖) := by
  have hc := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  rw [norm_sub_sq_real,hθ,hφ] at hc
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm θ φ)
  rw [hθ,hφ] at hu
  have hd : ‖θ-φ‖ ≤ 2 * ‖transverse φ θ‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real,mul_pow,transverse_sq hφ,hθ,hφ]
    nlinarith [mul_nonneg (show 0 ≤ ⟪θ,φ⟫ by linarith) (show 0 ≤ 1-⟪θ,φ⟫ by linarith)]
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
  rw [mul_left_comm, ← Real.norm_eq_abs, ← norm_smul, eq_sub_of_add_eq (split θ φ x).symm]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add le_rfl (transverse_bound hφ _))) (by norm_num)

theorem components (hR : 1 ≤ R) (θ x : Source n) :
    |⟪x,θ⟫| ≤ R * weight R 1 θ x ∧ ‖transverse θ x‖ ≤ weight R 1 θ x := by
  have hr := zero_lt_one.trans_le hR
  rw [weight,div_one]
  have ha := div_nonneg (abs_nonneg ⟪x,θ⟫) hr.le
  exact ⟨(div_le_iff₀' hr).mp (by linarith [norm_nonneg (transverse θ x)]),by linarith⟩

private theorem size (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (x : Source n) :
    ‖x‖ ≤ 2*R * weight R 1 θ x := by
  obtain ⟨ha,hb⟩ := components hR θ x
  have he := norm_add_le (⟪x,θ⟫ • θ) (transverse θ x)
  rw [transverse,add_sub_cancel,norm_smul,Real.norm_eq_abs,hθ,mul_one] at he
  change ‖x‖ ≤ |⟪x,θ⟫| + ‖transverse θ x‖ at he
  linarith [mul_le_mul_of_nonneg_right hR ((norm_nonneg _).trans hb)]

private theorem offset (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hclose : ‖θ-φ‖ ≤ 1) (hb : 1+R*‖θ-φ‖ ≤ 2*H) :
    let d := shift r l θ - shift r l φ
    ‖d‖ ≤ R ∧ ‖d‖ ≤ 2*H := by
  intro d
  have hd : d = ((1/2:ℝ) * -(r/l)) • J (θ-φ) := by
    simp only [d,shift,center,map_sub,smul_sub,smul_smul]
  have hp := zero_lt_one.trans_le hl
  have hs : |(1/2:ℝ) * -(r/l)| ≤ R := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_of_nonneg (div_nonneg hr hp.le)]
    linarith [div_le_self hr hl]
  rw [hd,norm_smul,Real.norm_eq_abs,J,ComplexStructure.norm_J]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) hclose).trans hs,
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by linarith)⟩

private theorem change_axis (hR : 1 ≤ R) (hθ : ‖θ‖ = 1)
    (hb : 1+R*‖θ-φ‖ ≤ 2*H) (z : Source n) :
    ‖transverse θ z‖ ≤ 2*H * weight R 1 φ z := by
  have hp : ‖transverse θ φ‖ ≤ ‖θ-φ‖ := by
    have h := transverse_bound hθ (φ-θ)
    rwa [sub,show transverse θ θ = 0 by rw [transverse,real_inner_self_eq_norm_sq,hθ,one_pow,one_smul,sub_self],
      sub_zero,norm_sub_rev] at h
  obtain ⟨ha,hc⟩ := components hR φ z
  have hw := (norm_nonneg _).trans hc
  rw [split φ θ z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul ha hp (norm_nonneg _) ((abs_nonneg _).trans ha))
    ((transverse_bound hθ _).trans hc)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb hw]

/-- Both longitudinal and transverse coordinates absorb the difference
of the two half-shifts on the dyadic chord scale H. -/
theorem widen (hR : 1 ≤ R) (hH : 1 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 2*R) (hl : 1 ≤ l)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hclose : ‖θ-φ‖ ≤ 1)
    (hb : 1+R*‖θ-φ‖ ≤ 2*H) (x z : Source n) :
    weight R H θ (x+z-(shift r l θ-shift r l φ)) ≤
      12 * (weight R 1 θ x * weight R 1 φ z) := by
  let d := shift r l θ - shift r l φ
  let F := weight R 1 θ x * weight R 1 φ z
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hH
  obtain ⟨h1,h2⟩ := offset hr hr' hl hclose hb
  have hx := one_le hR le_rfl θ x
  have hz := one_le hR le_rfl φ z
  have hx' : weight R 1 θ x ≤ F := le_mul_of_one_le_right (zero_le_one.trans hx) hz
  have hz' : weight R 1 φ z ≤ F := le_mul_of_one_le_left (zero_le_one.trans hz) hx
  have hf := hx.trans hx'
  have ha : |⟪x+z-d,θ⟫|/R ≤ 5*F := by
    apply (div_le_iff₀ hp).mpr
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hθ,mul_one]
    have ha := (size hR hθ x).trans (mul_le_mul_of_nonneg_left hx' (by positivity))
    have hc := (size hR hφ z).trans (mul_le_mul_of_nonneg_left hz' (by positivity))
    have hd : ‖d‖ ≤ R*F := h1.trans (le_mul_of_one_le_right hp.le hf)
    linarith only [ha,hc,hd,norm_add_le x z,norm_sub_le (x+z) d]
  have hc : ‖transverse θ (x+z-d)‖/H ≤ 6*F := by
    apply (div_le_iff₀ hq).mpr
    rw [sub,show transverse θ (x+z) = transverse θ x + transverse θ z by
      simp only [transverse,inner_add_left,add_smul]; abel]
    have ha := ((components hR θ x).2.trans hx').trans
      (le_mul_of_one_le_left (zero_le_one.trans hf) hH)
    have hc := (change_axis hR hθ hb z).trans (mul_le_mul_of_nonneg_left hz' (by positivity))
    have hd : ‖transverse θ d‖ ≤ 2*H*F :=
      ((transverse_bound hθ _).trans h2).trans (le_mul_of_one_le_right (by positivity) hf)
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ha hc)) hd).trans (by linarith only [mul_nonneg hq.le (zero_le_one.trans hf)]))
  change 1 + |⟪x+z-d,θ⟫|/R + ‖transverse θ (x+z-d)‖/H ≤ 12*F
  linarith only [hf,ha,hc]

end
end SedenionicHopf.TubeGeometry
