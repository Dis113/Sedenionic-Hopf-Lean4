import SedenionicHopf.TubeScale
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Mass of a tube in real dimension 2n

The mass bound for the crossing envelope also works when its
longitudinal radius R/H is less than one.
-/

namespace SedenionicHopf.TubeMass

open MeasureTheory EuclideanWirtinger Tube HopfCapChart
open scoped RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {R H : ℝ} {θ : Source n}

def mass (n : ℕ) := ∫ x : Source n, ((1+‖x‖)^(2*n+2))⁻¹

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  integral_nonneg (fun x => by positivity)

theorem decay_bound (hR : 0 < R) (hH : 0 < H) (hθ : ‖θ‖ = 1) :
    Integrable (fun x => (weight R H θ x ^ (2*n+2))⁻¹) ∧
    (∫ x, (weight R H θ x ^ (2*n+2))⁻¹) ≤ H^(2*n) * (R/H) * mass n := by
  let F := H⁻¹ • TubeScale.dilate θ (H/R)
  have hd : LinearMap.det F = (H^(2*n) * (R/H))⁻¹ := by
    rw [show F = H⁻¹ • TubeScale.dilate θ (H/R) from rfl, LinearMap.det_smul,
      TubeScale.det hθ, BargmannInput.dim, inv_pow, mul_inv, inv_div]
  have he : MeasurableEmbedding F :=
    F.continuous_of_finiteDimensional.measurableEmbedding
      (F.equivOfDetNeZero (by rw [hd]; positivity)).injective
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show LinearMap.det F ≠ 0 by rw [hd]; positivity)
  rw [hd,inv_inv,abs_of_pos (by positivity)] at hm
  let f := fun x : Source n => ((1+‖x‖)^(2*n+2))⁻¹
  have hf : Integrable f := by
    have hdim : Module.finrank ℝ (Source n) < 2*n+2 := by rw [BargmannInput.dim]; omega
    have hi := integrable_one_add_norm (μ := (volume : Measure (Source n)))
      (r := ((2*n+2 : ℕ) : ℝ)) (by exact_mod_cast hdim)
    convert hi using 1
    funext x
    unfold f
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hi : Integrable (f ∘ F) := by
    rw [← he.integrable_map_iff,hm]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hb (x : Source n) : 1 + ‖F x‖ ≤ weight R H θ x := by
    change 1 + ‖H⁻¹ • TubeScale.dilate θ (H/R) x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),TubeScale.apply,weight,add_assoc]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos hH hR),hθ]
    exact le_of_eq (by field_simp; ring)
  have hp (x) := (show 0 < 1+‖F x‖ by positivity).trans_le (hb x)
  have hl (x) : (weight R H θ x ^ (2*n+2))⁻¹ ≤ (f ∘ F) x :=
    (inv_le_inv₀ (pow_pos (hp x) _) (by positivity : 0 < (1+‖F x‖)^(2*n+2))).mpr
      (pow_le_pow_left₀ (by positivity) (hb x) _)
  have hj : Integrable (fun x => (weight R H θ x ^ (2*n+2))⁻¹) := by
    refine hi.mono' (((continuous_weight R H θ).pow _).inv₀
      fun x => (pow_pos (hp x) _).ne').aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hp x).le _))]
    exact hl x
  refine ⟨hj,(integral_mono hj hi hl).trans (le_of_eq ?_)⟩
  change (∫ x, f (F x)) = _
  rw [← he.integral_map,hm,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem major_bound (hR : 1 ≤ R) (hH : 1 ≤ H) (hθ : ‖θ‖ = 1) :
    Integrable (major R H θ) ∧ (∫ x, major R H θ x) ≤ mass n * H^(2*n-2) := by
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  obtain ⟨hi,hb⟩ := decay_bound hr hh hθ
  refine ⟨hi.const_mul _,?_⟩
  rw [show major R H θ = fun x => (R*H)⁻¹ * (weight R H θ x ^ (2*n+2))⁻¹ from rfl,
    integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  have hn : 0 < n := by
    by_contra! hz
    obtain rfl : n = 0 := by omega
    rw [Subsingleton.elim θ 0, norm_zero] at hθ
    exact zero_ne_one hθ
  rw [show H^(2*n) = H^(2*n-2) * H^2 by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

theorem bound (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) :
    Integrable (tube R θ) ∧ (∫ x, tube R θ x) ≤ mass n := by
  have hr := zero_lt_one.trans_le hR
  have hc := continuous_tube hR θ
  obtain ⟨hi,hm⟩ := major_bound hR le_rfl hθ
  have hle (x) : tube R θ x ≤ major R 1 θ x := by
    rw [tube,major,mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hw := one_le hR le_rfl θ x
    have := zero_lt_one.trans_le hw
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hw (by unfold order; omega))
  have ht : Integrable (tube R θ) := by
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (tube_nonneg hR θ x)]
    exact hle x
  exact ⟨ht,(integral_mono ht hi hle).trans (by simpa using hm)⟩

theorem profile_mass (hR : 1 ≤ R) (hθ : ‖θ‖ = 1) (r l : ℝ) :
    Integrable (profile R r l θ) ∧ (∫ x, profile R r l θ x) ≤ mass n := by
  obtain ⟨hi,hb⟩ := bound hR hθ
  refine ⟨hi.comp_add_right _, ?_⟩
  unfold profile
  rwa [integral_add_right_eq_self (tube R θ)]

end
end SedenionicHopf.TubeMass
