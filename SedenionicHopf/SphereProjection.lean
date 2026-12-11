import SedenionicHopf.OuterProjection

/-!
# The projection square function at a spherical tree level (20.19)

Use the same open half-space projections as in 20.18. An edge contributes
exactly one copy of the spectral density where the two indicators differ,
and zero elsewhere. Its endpoints can lie on the boundary. The exact energy
identity separates Plancherel from any estimate for the number of crossings.
-/

namespace SedenionicHopf.SphereProjection

open MeasureTheory Filter Finset OuterProjectionFourier OuterProjection
open scoped RealInnerProductSpace

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

private theorem integral_sq (f : L²) : (∫ x : V, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem integrable_sub_sq (f g : L²) :
    Integrable (fun x : V => ‖f x - g x‖ ^ 2) :=
  ((Lp.memLp (f - g)).ae_eq (Lp.coeFn_sub f g)).norm.integrable_sq

private theorem integral_sub_sq (f g : L²) :
    (∫ x : V, ‖f x - g x‖ ^ 2) = ‖f - g‖ ^ 2 := by
  refine (integral_congr_ae ?_).trans (integral_sq (f - g))
  filter_upwards [Lp.coeFn_sub f g] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm

variable (s : Finset ι) (u v : ι → V) (H : Lp ℂ 2 (volume : Measure V))

theorem integrable_edges :
    Integrable (fun x : V => ∑ i ∈ s, ‖project (u i) H x - project (v i) H x‖ ^ 2) :=
  integrable_finset_sum s fun i _ => integrable_sub_sq (project (u i) H) (project (v i) H)

theorem integral_edges_eq :
    (∫ x : V, ∑ i ∈ s, ‖project (u i) H x - project (v i) H x‖ ^ 2) =
      ∑ i ∈ s, ‖project (u i) H - project (v i) H‖ ^ 2 := by
  rw [integral_finset_sum s (fun i _ => integrable_sub_sq (project (u i) H) (project (v i) H))]
  exact sum_congr rfl fun _ _ => integral_sub_sq _ _

/-- The two half-space multipliers are evaluated on a common conull set. -/
theorem frequency_edges_eq :
    ∀ᵐ ξ : V, (∑ i ∈ s, ‖fourier (project (u i) H) ξ - fourier (project (v i) H) ξ‖ ^ 2) =
      ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) * ‖fourier H ξ‖ ^ 2 := by
  have ha (w : ι → V) : ∀ᵐ ξ : V, ∀ i ∈ s,
      fourier (project (w i) H) ξ = if 0 < ⟪ξ, w i⟫ then fourier H ξ else 0 :=
    (ae_ball_iff s.countable_toSet).mpr fun i _ => fourier_project_ae (w i) H
  filter_upwards [ha u, ha v] with ξ hu hv
  calc
    _ = ∑ i ∈ s.filter (fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)), ‖fourier H ξ‖ ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      rw [hu i hi, hv i hi]
      by_cases h : 0 < ⟪ξ, u i⟫ <;> by_cases h' : 0 < ⟪ξ, v i⟫ <;> simp [h, h']
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem integrable_crossings :
    Integrable (fun ξ : V =>
      ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) * ‖fourier H ξ‖ ^ 2) :=
  (integrable_finset_sum s fun i _ =>
    integrable_sub_sq (fourier (project (u i) H)) (fourier (project (v i) H))).congr
      (frequency_edges_eq s u v H)

/-- Exact spectral energy, with the crossing multiplicity inside the integral. -/
theorem norm_edges_eq :
    (∑ i ∈ s, ‖project (u i) H - project (v i) H‖ ^ 2) =
      ∫ ξ : V, ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) * ‖fourier H ξ‖ ^ 2 := by
  calc
    _ = ∫ ξ : V, ∑ i ∈ s, ‖fourier (project (u i) H) ξ - fourier (project (v i) H) ξ‖ ^ 2 := by
      rw [integral_finset_sum s (fun i _ =>
        integrable_sub_sq (fourier (project (u i) H)) (fourier (project (v i) H)))]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_sub_sq, ← map_sub, fourier.norm_map]
    _ = _ := integral_congr_ae (frequency_edges_eq s u v H)

/-- A uniform crossing count controls the sum of the squared edge norms. -/
theorem norm_edges_le {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ ξ : V, ξ ≠ 0 →
      ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) ≤ K) :
    (∑ i ∈ s, ‖project (u i) H - project (v i) H‖ ^ 2) ≤ K * ‖H‖ ^ 2 := by
  have ht : Integrable (fun ξ : V => ‖fourier H ξ‖ ^ 2) := (Lp.memLp _).norm.integrable_sq
  rw [norm_edges_eq]
  refine (integral_mono_ae (integrable_crossings s u v H) (ht.const_mul K) ?_).trans_eq ?_
  · filter_upwards with ξ
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hξ : ξ = 0
    · simpa [hξ] using hK
    · exact hc ξ hξ
  · rw [integral_const_mul, integral_sq, fourier.norm_map]

/-- Spatial square function estimate for the given finite family of edges. -/
theorem integral_edges_le {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ ξ : V, ξ ≠ 0 →
      ((s.filter fun i => ¬ (0 < ⟪ξ, u i⟫ ↔ 0 < ⟪ξ, v i⟫)).card : ℝ) ≤ K) :
    (∫ x : V, ∑ i ∈ s, ‖project (u i) H x - project (v i) H x‖ ^ 2) ≤ K * ∫ x : V, ‖H x‖ ^ 2 := by
  rw [integral_edges_eq, integral_sq]
  exact norm_edges_le s u v H hK hc

end

end SedenionicHopf.SphereProjection
