import SedenionicHopf.ExponentialKernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Holomorphic polarization of the flat Gaussian diagonal

The diagonal identity for a finite holomorphic coordinate family determines
its polarized kernel.  Two applications of the one-variable identity theorem
prove this directly; no off-diagonal identity is assumed.
-/

namespace SedenionicHopf.HolomorphicPolarization

open Filter Metric Set
open scoped Topology BigOperators ComplexConjugate

noncomputable section

/-- Reflection in both source and target preserves complex differentiability. -/
theorem hasDerivAt_conj_reflection {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj f') z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    change Filter.map _ _ ≤ _
    exact (Complex.conjLIE.toHomeomorph.map_punctured_nhds_eq z).le
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hh := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp hf).comp hc)
  simpa only [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, map_mul, map_inv₀,
    map_sub, Complex.conj_conj] using hh

/-- The reflected holomorphic function is holomorphic on the same centered disk. -/
theorem differentiableOn_conj_reflection {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    DifferentiableOn ℂ (fun w => conj (f (conj w))) (ball 0 R) := by
  intro z hz
  have hz' : conj z ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using hz
  exact (hasDerivAt_conj_reflection
    ((hf.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt)).differentiableAt
      |>.differentiableWithinAt

/-- Vanishing on a real interval forces a holomorphic function to vanish on the disk. -/
theorem eq_zero_on_ball_of_real_interval {f : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hreal : ∀ t : ℝ, |t| < R → f (t : ℂ) = 0) :
    EqOn f 0 (ball 0 R) := by
  have hcl : (0 : ℂ) ∈ closure ({z | f z = 0} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min R ε / 2
    have ht : 0 < t := div_pos (lt_min hR hε) (by norm_num)
    have htR : t < R := by
      have h := min_le_left R ε
      dsimp [t]
      linarith
    have htε : t < ε := by
      have h := min_le_right R ε
      dsimp [t]
      linarith
    refine ⟨(t : ℂ), ⟨hreal t (by rwa [abs_of_pos ht]), ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ne_of_gt ht
    · simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht] using htε
  exact (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball (0 : ℂ) R).isPreconnected (by simpa using hR) hcl

/-- Separate one-variable identity theorems extend vanishing on a real square. -/
theorem eq_zero_on_bidisk_of_real_square {S : ℂ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hs : ∀ t ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun s => S s t) (ball 0 r))
    (ht : ∀ s ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (S s) (ball 0 r))
    (hreal : ∀ s : ℝ, |s| < r → ∀ t : ℝ, |t| < r → S s t = 0) :
    ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, S s t = 0 := by
  have hfirst (t : ℝ) (ht' : |t| < r) : EqOn (fun s => S s t) 0 (ball 0 r) := by
    apply eq_zero_on_ball_of_real_interval hr
    · apply hs t
      simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht'
    · intro s hs'
      exact hreal s hs' t ht'
  intro s hs' t ht'
  exact eq_zero_on_ball_of_real_interval hr (ht s hs')
    (fun u hu => hfirst u hu hs') ht'

/-- The holomorphic difference whose restriction to `w = conj z` is the diagonal defect. -/
def complexifiedDifference {d : ℕ} (G : ℂ → Fin d → ℂ) (z w : ℂ) : ℂ :=
  (∑ j, G z j * conj (G (conj w) j)) - Complex.exp (Real.pi * z * w)

/-- Coordinates in which the Gaussian diagonal becomes a real square. -/
def rotatedDifference {d : ℕ} (G : ℂ → Fin d → ℂ) (s t : ℂ) : ℂ :=
  complexifiedDifference G (s + Complex.I * t) (s - Complex.I * t)

private theorem differentiableOn_complexifiedDifference_comp {d : ℕ}
    {G : ℂ → Fin d → ℂ} {R : ℝ}
    (hG : ∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R))
    {U : Set ℂ} {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U)
    (hb : DifferentiableOn ℂ b U) (haU : MapsTo a U (ball 0 R))
    (hbU : MapsTo b U (ball 0 R)) :
    DifferentiableOn ℂ (fun z => complexifiedDifference G (a z) (b z)) U := by
  apply DifferentiableOn.sub
  · apply DifferentiableOn.sum
    intro j _
    exact ((hG j).comp ha haU).mul
      ((differentiableOn_conj_reflection (hG j)).comp hb hbU)
  · exact ((ha.const_mul (Real.pi : ℂ)).mul hb).cexp

private theorem rotated_arguments_mem_ball {R : ℝ} (hR : 0 < R) {s t : ℂ}
    (hs : s ∈ ball 0 (R / 4)) (ht : t ∈ ball 0 (R / 4)) :
    s + Complex.I * t ∈ ball 0 R ∧ s - Complex.I * t ∈ ball 0 R := by
  simp only [mem_ball, dist_zero_right] at hs ht ⊢
  have hb : ‖s‖ + ‖Complex.I * t‖ < R := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using
      (show ‖s‖ + ‖t‖ < R by linarith)
  exact ⟨(norm_add_le _ _).trans_lt hb, (norm_sub_le _ _).trans_lt hb⟩

private theorem differentiableOn_rotatedDifference_left {d : ℕ}
    {G : ℂ → Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : ∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R))
    {t : ℂ} (ht : t ∈ ball 0 (R / 4)) :
    DifferentiableOn ℂ (fun s => rotatedDifference G s t) (ball 0 (R / 4)) := by
  apply differentiableOn_complexifiedDifference_comp hG
  · exact differentiableOn_id.add_const _
  · exact differentiableOn_id.sub_const _
  · intro s hs
    exact (rotated_arguments_mem_ball hR hs ht).1
  · intro s hs
    exact (rotated_arguments_mem_ball hR hs ht).2

private theorem differentiableOn_rotatedDifference_right {d : ℕ}
    {G : ℂ → Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hG : ∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R))
    {s : ℂ} (hs : s ∈ ball 0 (R / 4)) :
    DifferentiableOn ℂ (rotatedDifference G s) (ball 0 (R / 4)) := by
  apply differentiableOn_complexifiedDifference_comp hG
  · exact (differentiableOn_id.const_mul _).const_add _
  · exact (differentiableOn_id.const_mul _).const_sub _
  · intro t ht
    exact (rotated_arguments_mem_ball hR hs ht).1
  · intro t ht
    exact (rotated_arguments_mem_ball hR hs ht).2

private theorem rotatedDifference_eq_zero_real {d : ℕ} {G : ℂ → Fin d → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hdiag : ∀ z ∈ ball (0 : ℂ) R,
      (∑ j, ‖G z j‖ ^ 2) = Real.exp (Real.pi * ‖z‖ ^ 2))
    {s t : ℝ} (hs : |s| < R / 4) (ht : |t| < R / 4) :
    rotatedDifference G s t = 0 := by
  have hs' : (s : ℂ) ∈ ball 0 (R / 4) := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs
  have ht' : (t : ℂ) ∈ ball 0 (R / 4) := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
  let z : ℂ := s + Complex.I * t
  have hz : z ∈ ball 0 R := (rotated_arguments_mem_ball hR hs' ht').1
  have he : (s : ℂ) - Complex.I * t = conj z := by
    simp [z, map_add, map_mul, Complex.conj_I]
    ring
  change complexifiedDifference G z ((s : ℂ) - Complex.I * t) = 0
  rw [he]
  unfold complexifiedDifference
  simp only [Complex.conj_conj, Complex.mul_conj', ← mul_assoc]
  rw [mul_assoc, Complex.mul_conj']
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_sum, hdiag z hz, sub_self]

/-- A flat Gaussian diagonal forces the literal polarized Gaussian kernel on
an explicitly smaller disk. The only functional hypothesis is holomorphicity
of each of the finitely many coordinates. -/
theorem polarized_kernel_eq_on_ball {d : ℕ} {G : ℂ → Fin d → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hG : ∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R))
    (hdiag : ∀ z ∈ ball (0 : ℂ) R,
      (∑ j, ‖G z j‖ ^ 2) = Real.exp (Real.pi * ‖z‖ ^ 2)) :
    ∀ z ∈ ball (0 : ℂ) (R / 8), ∀ w ∈ ball (0 : ℂ) (R / 8),
      (∑ j, G z j * star (G w j)) = Complex.exp (Real.pi * z * star w) := by
  have hzero : ∀ s ∈ ball (0 : ℂ) (R / 4), ∀ t ∈ ball (0 : ℂ) (R / 4),
      rotatedDifference G s t = 0 := by
    apply eq_zero_on_bidisk_of_real_square (by positivity)
    · exact fun _ ht => differentiableOn_rotatedDifference_left hR hG ht
    · exact fun _ hs => differentiableOn_rotatedDifference_right hR hG hs
    · exact fun _ hs _ ht => rotatedDifference_eq_zero_real hR hdiag hs ht
  intro z hz w hw
  simp only [mem_ball, dist_zero_right] at hz hw
  let s : ℂ := (z + conj w) / 2
  let t : ℂ := (z - conj w) / (2 * Complex.I)
  have hs_bound : ‖s‖ ≤ (‖z‖ + ‖w‖) / 2 := by
    dsimp [s]
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (by simpa using norm_add_le z (conj w)) (by norm_num)
  have ht_bound : ‖t‖ ≤ (‖z‖ + ‖w‖) / 2 := by
    dsimp [t]
    rw [norm_div]
    norm_num only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact div_le_div_of_nonneg_right (by simpa using norm_sub_le z (conj w)) (by norm_num)
  have hs : s ∈ ball (0 : ℂ) (R / 4) := by
    simp only [mem_ball, dist_zero_right]
    linarith
  have ht : t ∈ ball (0 : ℂ) (R / 4) := by
    simp only [mem_ball, dist_zero_right]
    linarith
  have hz' : s + Complex.I * t = z := by
    dsimp [s, t]
    field_simp
    ring
  have hw' : s - Complex.I * t = conj w := by
    dsimp [s, t]
    field_simp
    ring
  have he := hzero s hs t ht
  change complexifiedDifference G (s + Complex.I * t) (s - Complex.I * t) = 0 at he
  rw [hz', hw'] at he
  simpa only [complexifiedDifference, Complex.conj_conj, sub_eq_zero, Complex.star_def] using he

/-- No finite holomorphic coordinate family has exactly flat Gaussian squared norm
on any nonempty complex disk. -/
theorem not_finite_flat_holomorphic_lift_on_disk (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ G : ℂ → Fin d → ℂ,
      (∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R)) ∧
      (∀ z ∈ ball (0 : ℂ) R,
        (∑ j, ‖G z j‖ ^ 2) = Real.exp (Real.pi * ‖z‖ ^ 2)) := by
  rintro ⟨G, hG, hdiag⟩
  exact ExponentialKernel.not_finite_flat_kernel_on_disk (R / 8) (by positivity) d
    ⟨G, polarized_kernel_eq_on_ball hR hG hdiag⟩

/-- Restricting to one complex coordinate line excludes an exactly flat finite
holomorphic lift in every positive complex source dimension. -/
theorem not_finite_flat_holomorphic_lift_on_ball (n : ℕ) [NeZero n]
    (R : ℝ) (hR : 0 < R) (d : ℕ) :
    ¬ ∃ G : EuclideanSpace ℂ (Fin n) → Fin d → ℂ,
      (∀ j, DifferentiableOn ℂ (fun z => G z j) (ball 0 R)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R,
        (∑ j, ‖G z j‖ ^ 2) = Real.exp (Real.pi * ‖z‖ ^ 2)) := by
  rintro ⟨G, hG, hdiag⟩
  let line : ℂ → EuclideanSpace ℂ (Fin n) :=
    fun z => z • EuclideanSpace.single (0 : Fin n) (1 : ℂ)
  have hline : Differentiable ℂ line := differentiable_id.smul_const _
  have hnorm (z : ℂ) : ‖line z‖ = ‖z‖ := by
    simp [line, norm_smul, EuclideanSpace.norm_single]
  have hmaps : MapsTo line (ball (0 : ℂ) R) (ball 0 R) := by
    intro z hz
    simpa only [mem_ball, dist_zero_right, hnorm] using hz
  apply not_finite_flat_holomorphic_lift_on_disk R hR d
  refine ⟨fun z => G (line z), ?_, ?_⟩
  · intro j
    exact (hG j).comp hline.differentiableOn hmaps
  · intro z hz
    simpa only [hnorm] using hdiag (line z) (hmaps hz)

end
end SedenionicHopf.HolomorphicPolarization
