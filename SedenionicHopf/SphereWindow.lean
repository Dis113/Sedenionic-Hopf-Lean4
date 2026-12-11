import SedenionicHopf.OuterBudget

/-!
# Translated windows on the complex source in Theorem 20.19

Use real dimension m = 2n. The center measure has density 1/R^m.
The weight decays with exponent 2m and has fixed total mass after
normalization. The same weight works for the root and every edge level.
-/

namespace SedenionicHopf.SphereWindow

open MeasureTheory EuclideanWirtinger OuterBudget Finset
open scoped SchwartzMap

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

/-- The first coordinate is a center y, the second the spatial point x. -/
def gamma (n : ℕ) (R : ℝ) : Measure (Source n) :=
  ENNReal.ofReal ((R^(2*n))⁻¹) • volume

instance gamma_finite (n : ℕ) (R : ℝ) : SFinite (gamma n R) := by unfold gamma; infer_instance

def plane (n : ℕ) (R : ℝ) : Measure (Source n × Source n) := (gamma n R).prod volume

variable {n : ℕ}

def scaled (R : ℝ) (y x : Source n) : Source n := R⁻¹ • (x-y)

def bracket (R : ℝ) (y x : Source n) : ℝ := 1 + ‖x-y‖ / R

def decay (z : Source n) : ℝ := ((1+‖z‖)^(4*n))⁻¹

def mass (n : ℕ) : ℝ := ∫ z : Source n, decay z

variable {R : ℝ}

theorem one (hR : 0 < R) (y x : Source n) : 1 ≤ bracket R y x :=
  le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR.le)

theorem scaled_norm (hR : 0 < R) (y x : Source n) :
    1 + ‖scaled R y x‖ = bracket R y x := by
  rw [scaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_eq_div,bracket]

theorem finite_decay (hn : 2 ≤ n) : Integrable (decay (n := n)) := by
  have hdim : Module.finrank ℝ (Source n) < 4*n := by rw [BargmannInput.dim]; omega
  obtain ⟨_,_,h⟩ := PatchWeight.mass (volume : Measure (Source n)) hdim
  convert (h zero_lt_one 0).1 using 1
  funext z
  simp [PatchWeight.weight,decay]

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := integral_nonneg fun z => by unfold decay; positivity

/-- The normalization of the center measure cancels the real Jacobian in dimension 2n. -/
theorem normalize (hR : 0 < R) (φ : Source n → ℝ) (x : Source n) :
    (∫ y, φ (scaled R y x) ∂gamma n R) = ∫ t, φ t := by
  unfold gamma scaled
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_sub_left_eq_self (μ := volume) (fun z => φ (R⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume φ hR.le,
    BargmannInput.dim, inv_smul_smul₀ (by positivity : R^(2*n) ≠ 0)]

/-- A uniform way of integrating spatial factors multiplied by translates.
No continuity or boundedness of the spatial factor is needed. -/
theorem product (hR : 0 < R) {φ g : Source n → ℝ}
    (hφ : Integrable φ) (hg : Integrable g) :
    Integrable (fun p => φ (scaled R p.1 p.2) * g p.2) (plane n R) ∧
    (∫ p, φ (scaled R p.1 p.2) * g p.2 ∂plane n R) = (∫ t, φ t) * ∫ x, g x := by
  let k (p : Source n × Source n) := φ (scaled R p.1 p.2) * g p.2
  have hs : Integrable (fun z => φ (R⁻¹ • z)) :=
    hφ.comp_smul (inv_ne_zero hR.ne')
  have hj : Integrable k (volume.prod volume) := by
    have hi := hs.mul_prod hg
    have he := (MeasurePreserving.prod (Measure.measurePreserving_neg (volume : Measure (Source n)))
        (MeasurePreserving.id (volume : Measure (Source n)))).comp
          (measurePreserving_sub_prod volume volume)
    simpa only [Function.comp_def,Prod.map,neg_sub,id_eq,k,scaled]
      using (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  have h : Integrable k (plane n R) := by
    have e : plane n R = ENNReal.ofReal ((R^(2*n))⁻¹) • ((volume : Measure (Source n)).prod
        (volume : Measure (Source n))) := by
      ext s hs
      rw [plane,gamma,Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs,
        lintegral_smul_measure]
    rw [e]
    exact hj.smul_measure ENNReal.ofReal_ne_top
  refine ⟨h, ?_⟩
  rw [plane, integral_prod_symm k h]
  simp only [k,integral_mul_const,normalize hR,integral_const_mul]

theorem weighted (hn : 2 ≤ n) (hR : 0 < R) {g : Source n → ℝ} (hg : Integrable g) :
    Integrable (fun p => (bracket R p.1 p.2 ^ (4*n))⁻¹ * g p.2) (plane n R) ∧
    (∫ p, (bracket R p.1 p.2 ^ (4*n))⁻¹ * g p.2 ∂plane n R) = mass n * ∫ x, g x := by
  simpa only [decay, scaled_norm hR, mass] using product hR (finite_decay hn) hg

variable {C : ℝ}

def row (W : Source n × Source n → ℝ) (y : Source n) := ∫ x, W (y,x)

theorem average {W : Source n × Source n → ℝ} (hw : Bound (plane n R) W C) :
    Bound (gamma n R) (row W) C := by
  refine ⟨hw.1.integral_prod_left,fun _ => integral_nonneg fun _ => hw.2.1 _,?_⟩
  unfold row
  rw [← integral_prod _ hw.1]
  exact hw.2.2

def localize (R : ℝ) (u : Source n → ℝ) (t : Source n × Source n) :=
  (bracket R t.1 t.2 ^ (4*n))⁻¹ * u t.2

theorem local_bound (hn : 2 ≤ n) (hR : 0 < R) {u : Source n → ℝ} (hu : Bound volume u C) :
    Bound (plane n R) (localize R u) (mass n * C) := by
  obtain ⟨hi,he⟩ := weighted hn hR hu.1
  exact ⟨hi,fun t => mul_nonneg (inv_nonneg.mpr (pow_nonneg
    (zero_le_one.trans (one hR _ _)) _)) (hu.2.1 _),he.trans_le
      (mul_le_mul_of_nonneg_left hu.2.2 (mass_nonneg n))⟩

theorem window (hR : 0 < R) {u χ : Source n → ℝ} (hi : Integrable fun z => χ z ^ 2)
    (hn : (∫ z, χ z ^ 2) = 1) (hu : Bound volume u C) :
    Bound (plane n R) (fun t => χ (scaled R t.1 t.2) ^ 2 * u t.2) C := by
  obtain ⟨ht,he⟩ := product hR hi hu.1
  rw [hn,one_mul] at he
  exact ⟨ht,fun t => mul_nonneg (sq_nonneg _) (hu.2.1 _), he.trans_le hu.2.2⟩

/-- Any even order of polynomial decay for a real Schwartz cutoff. -/
theorem decay_bound (χ : 𝓢(Source n,ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, (1 + ‖z‖)^(2*k) * χ z ^ 2 ≤ C := by
  let C := 2 ^ k * (Iic (k,0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) χ
  refine ⟨C^2,sq_nonneg _,fun z => ?_⟩
  have h : (1 + ‖z‖) ^ k * ‖χ z‖ ≤ C := by
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl χ z
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul,mul_comm k] at h'

end
end SedenionicHopf.SphereWindow
