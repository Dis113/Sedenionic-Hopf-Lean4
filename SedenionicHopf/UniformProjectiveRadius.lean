import SedenionicHopf.UniformProjectiveLocal

namespace SedenionicHopf.UniformProjectiveChart

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Normalization of the projected vector in the affine chart of `innerSL ℂ e`. -/
def normalizedProjection (p : Projectivization ℂ E) (e : E) : E :=
  (@inner ℂ E _ e (lineProjection p e))⁻¹ • lineProjection p e

/-- The normalized projected vector is one in the chosen affine coordinate. -/
theorem inner_normalizedProjection (p : Projectivization ℂ E) (e : E)
    (h : @inner ℂ E _ e (lineProjection p e) ≠ 0) :
    @inner ℂ E _ e (normalizedProjection p e) = 1 := by
  simp [normalizedProjection, inner_smul_right, h]

/-- Affine normalization supplies actual nonvanishing. -/
theorem normalizedProjection_ne_zero (p : Projectivization ℂ E) (e : E)
    (h : @inner ℂ E _ e (lineProjection p e) ≠ 0) :
    normalizedProjection p e ≠ 0 := by
  intro hz
  have hi := inner_normalizedProjection p e h
  rw [hz, inner_zero_right] at hi
  exact zero_ne_one hi

/-- The normalized projected vector represents the same actual projective point. -/
theorem projectivization_normalizedProjection (p : Projectivization ℂ E) (e : E)
    (h : @inner ℂ E _ e (lineProjection p e) ≠ 0) :
    Projectivization.mk ℂ (normalizedProjection p e) (normalizedProjection_ne_zero p e h) = p := by
  have hK : lineProjection p e ≠ 0 := by
    intro hz
    exact h (by rw [hz, inner_zero_right])
  calc
    Projectivization.mk ℂ (normalizedProjection p e) (normalizedProjection_ne_zero p e h) =
        Projectivization.mk ℂ (lineProjection p e) hK := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨(@inner ℂ E _ e (lineProjection p e))⁻¹, rfl⟩
    _ = p := projectivization_lineProjection p e hK

/-- The projected affine denominator detects exactly the same chart as a
nonzero homogeneous representative. -/
theorem inner_ne_zero_of_projection {v e : E} (hv : v ≠ 0)
    (h : @inner ℂ E _ e (lineProjection (Projectivization.mk ℂ v hv) e) ≠ 0) :
    @inner ℂ E _ e v ≠ 0 := by
  intro hz
  apply h
  rw [lineProjection_mk_apply, inner_smul_right, hz, mul_zero]

/-- On a local lift the normalization is the literal holomorphic affine quotient. -/
theorem normalizedProjection_mk {v e : E} (hv : v ≠ 0)
    (h : @inner ℂ E _ e v ≠ 0) :
    normalizedProjection (Projectivization.mk ℂ v hv) e =
      (@inner ℂ E _ e v)⁻¹ • v := by
  have hve : @inner ℂ E _ v e ≠ 0 := by
    intro hz
    exact h (inner_eq_zero_symm.mp hz)
  have hV : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  simp only [normalizedProjection, lineProjection_mk_apply, inner_smul_right, smul_smul]
  congr 1
  push_cast
  field_simp [hV, hve, h]
  ring

private theorem inner_self_of_norm_one {e : E} (he : ‖e‖ = 1) : @inner ℂ E _ e e = 1 := by
  simp [inner_self_eq_norm_sq_to_K, he]

/-- A vector within one eighth of a unit vector has a safely nonzero affine coordinate. -/
theorem inner_ne_zero_of_norm_sub_le {e K : E} (he : ‖e‖ = 1)
    (hK : ‖K - e‖ ≤ (1 : ℝ) / 8) : @inner ℂ E _ e K ≠ 0 := by
  have ha : ‖@inner ℂ E _ e K - 1‖ ≤ (1 : ℝ) / 8 := by
    rw [← inner_self_of_norm_one he, ← inner_sub_right]
    exact (norm_inner_le_norm (𝕜 := ℂ) e (K - e)).trans (by simpa [he] using hK)
  intro hz
  rw [hz] at ha
  norm_num at ha

/-- The normalized vector in this small projective chart stays within one half
of its center, with an absolute constant independent of target dimension. -/
theorem norm_normalizedProjection_sub_le {p : Projectivization ℂ E} {e : E}
    (he : ‖e‖ = 1) (hK : ‖lineProjection p e - e‖ ≤ (1 : ℝ) / 8) :
    ‖normalizedProjection p e - e‖ ≤ (1 : ℝ) / 2 := by
  let K := lineProjection p e
  let a := @inner ℂ E _ e K
  have ha0 : a ≠ 0 := inner_ne_zero_of_norm_sub_le he hK
  have ha : ‖a - 1‖ ≤ (1 : ℝ) / 8 := by
    change ‖@inner ℂ E _ e K - 1‖ ≤ _
    rw [← inner_self_of_norm_one he, ← inner_sub_right]
    exact (norm_inner_le_norm (𝕜 := ℂ) e (K - e)).trans (by simpa [he] using hK)
  have haLower : (7 : ℝ) / 8 ≤ ‖a‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) a
    rw [norm_one, norm_sub_rev] at ht
    linarith
  have hNum : ‖K - a • e‖ ≤ (1 : ℝ) / 4 := by
    have heq : K - a • e = (K - e) - (a - 1) • e := by module
    rw [heq]
    calc
      ‖K - e - (a - 1) • e‖ ≤ ‖K - e‖ + ‖(a - 1) • e‖ := norm_sub_le _ _
      _ = ‖K - e‖ + ‖a - 1‖ := by rw [norm_smul, he, mul_one]
      _ ≤ (1 : ℝ) / 4 := by change ‖K - e‖ ≤ _ at hK; linarith
  have heq : normalizedProjection p e - e = a⁻¹ • (K - a • e) := by
    change a⁻¹ • K - e = a⁻¹ • (K - a • e)
    simp only [smul_sub, smul_smul,
      inv_mul_cancel₀ ha0, one_smul]
  rw [heq, norm_smul, norm_inv, ← div_eq_inv_mul]
  apply (div_le_iff₀ (norm_pos_iff.mpr ha0)).mpr
  linarith

/-- A fixed radius valid in every source and target dimension. -/
def chartRadius : ℝ := 1 / (16 * Real.sqrt Real.pi)

theorem chartRadius_pos : 0 < chartRadius := by
  unfold chartRadius
  exact div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The intrinsic projected section remains within one eighth of its unit
center throughout the fixed-radius source ball. -/
theorem norm_lineProjection_apply_sub_center_le
    {f : V → Projectivization ℂ E} (h : ∀ x, HasContractiveMetricAt f x)
    {x z : V} {e : E} (he : ‖e‖ = 1) (heline : e ∈ (f x).submodule)
    (hz : z ∈ ball x chartRadius) :
    ‖lineProjection (f z) e - e‖ ≤ (1 : ℝ) / 8 := by
  have hfix : lineProjection (f x) e = e := (lineProjection_apply_eq_self_iff _ _).mpr heline
  have hdist : ‖z - x‖ ≤ chartRadius := (mem_ball_iff_norm.mp hz).le
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    ‖lineProjection (f z) e - e‖ = ‖lineProjection (f z) e - lineProjection (f x) e‖ := by rw [hfix]
    _ ≤ ((2 * Real.sqrt Real.pi) * ‖e‖) * ‖z - x‖ := norm_lineProjection_apply_sub_le h x z e
    _ ≤ (2 * Real.sqrt Real.pi) * chartRadius := by rw [he, mul_one]; gcongr
    _ = (1 : ℝ) / 8 := by unfold chartRadius; field_simp; ring

/-- Every actual projective line has a unit vector in the original Hilbert norm. -/
theorem exists_unit_vector_in_line (p : Projectivization ℂ E) :
    ∃ e : E, ‖e‖ = 1 ∧ e ∈ p.submodule := by
  let v : E := p.rep
  have hv : v ≠ 0 := p.rep_nonzero
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨((‖v‖ : ℝ) : ℂ)⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v), hnorm]
  · apply p.submodule.smul_mem
    rw [p.submodule_eq]
    exact Submodule.mem_span_singleton_self v

/-- The normalized projection is holomorphic throughout the fixed-radius
chart, proved by comparison with the actual local holomorphic lifts. -/
theorem differentiableOn_normalizedProjection
    {f : V → Projectivization ℂ E} (h : ∀ x, HasContractiveMetricAt f x)
    {x : V} {e : E} (he : ‖e‖ = 1) (heline : e ∈ (f x).submodule) :
    DifferentiableOn ℂ (fun z => normalizedProjection (f z) e) (ball x chartRadius) := by
  intro z hz
  obtain ⟨U, hU, hzU, F, hF, h0, hrep, _⟩ := h z
  have hden (y : V) (hy : y ∈ ball x chartRadius) :
      @inner ℂ E _ e (lineProjection (f y) e) ≠ 0 :=
    inner_ne_zero_of_norm_sub_le he (norm_lineProjection_apply_sub_center_le h he heline hy)
  have hLF : @inner ℂ E _ e (F z) ≠ 0 := by
    apply inner_ne_zero_of_projection (h0 z hzU)
    rw [hrep z hzU]
    exact hden z hz
  have hdF := hF.differentiableAt (hU.mem_nhds hzU)
  have hd := (((innerSL ℂ e).differentiableAt.comp z hdF).inv hLF).smul hdF
  have heq : (fun y => normalizedProjection (f y) e) =ᶠ[𝓝 z]
      (fun y => (@inner ℂ E _ e (F y))⁻¹ • F y) := by
    filter_upwards [hU.mem_nhds hzU, isOpen_ball.mem_nhds hz] with y hyU hyB
    have hLy : @inner ℂ E _ e (F y) ≠ 0 := by
      apply inner_ne_zero_of_projection (h0 y hyU)
      rw [hrep y hyU]
      exact hden y hyB
    rw [← hrep y hyU]
    exact normalizedProjection_mk (h0 y hyU) hLy
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- The affine correction at the center vanishes exactly. -/
theorem normalizedProjection_center
    {f : V → Projectivization ℂ E} {x : V} {e : E}
    (he : ‖e‖ = 1) (heline : e ∈ (f x).submodule) :
    normalizedProjection (f x) e = e := by
  rw [normalizedProjection, (lineProjection_apply_eq_self_iff _ _).mpr heline,
    inner_self_of_norm_one he, inv_one, one_smul]

/-- A dimension-uniform centered affine chart, constructed from the actual
contractive projective map. Its coordinates take values in the orthogonal
complement of a unit vector, without choosing a target basis. -/
theorem exists_uniform_affine_chart
    {f : V → Projectivization ℂ E} (h : ∀ x, HasContractiveMetricAt f x) (x : V) :
    ∃ (e : E) (g : V → E), ‖e‖ = 1 ∧
      DifferentiableOn ℂ g (ball x chartRadius) ∧ g x = 0 ∧
      (∀ z ∈ ball x chartRadius, @inner ℂ E _ e (g z) = 0) ∧
      (∀ z ∈ ball x chartRadius, ‖g z‖ ≤ (1 : ℝ) / 2) ∧
      ∃ h0 : ∀ z ∈ ball x chartRadius, e + g z ≠ 0,
        ∀ z (hz : z ∈ ball x chartRadius), Projectivization.mk ℂ (e + g z) (h0 z hz) = f z := by
  obtain ⟨e, he, heline⟩ := exists_unit_vector_in_line (f x)
  let g : V → E := fun z => normalizedProjection (f z) e - e
  have hden (z : V) (hz : z ∈ ball x chartRadius) :
      @inner ℂ E _ e (lineProjection (f z) e) ≠ 0 :=
    inner_ne_zero_of_norm_sub_le he (norm_lineProjection_apply_sub_center_le h he heline hz)
  have hsum (z : V) : e + g z = normalizedProjection (f z) e := by dsimp [g]; abel
  refine ⟨e, g, he, (differentiableOn_normalizedProjection h he heline).sub_const e,
    ?_, ?_, ?_, ?_⟩
  · simp [g, normalizedProjection_center he heline]
  · intro z hz
    simp only [g, inner_sub_right, inner_normalizedProjection _ _ (hden z hz),
      inner_self_of_norm_one he, sub_self]
  · intro z hz
    exact norm_normalizedProjection_sub_le he (norm_lineProjection_apply_sub_center_le h he heline hz)
  · have h0 : ∀ z ∈ ball x chartRadius, e + g z ≠ 0 := by
      intro z hz
      rw [hsum]
      exact normalizedProjection_ne_zero _ _ (hden z hz)
    refine ⟨h0, ?_⟩
    intro z hz
    simpa only [hsum] using projectivization_normalizedProjection (f z) e (hden z hz)

end
end SedenionicHopf.UniformProjectiveChart
