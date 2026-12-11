import SedenionicHopf.TubeGeometry

/-!
# A single short tube controlling the product of two decays

Choose an approximate minimizer for the product of the weights.
The displacement from this point is transverse to each axis up to the
size of the product. The chord then shortens the longitudinal radius.
-/

namespace SedenionicHopf.TubeCross

open EuclideanWirtinger Tube HopfCapChart TubeGeometry
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {R H : ℝ} {θ φ : Source n}

private theorem near (F : Source n → ℝ) (hf : ∀ x, 1 ≤ F x) :
    ∃ z, ∀ x, F z ≤ 2 * F x := by
  have hn := Set.range_nonempty F
  have hs : 1 ≤ sInf (Set.range F) := le_csInf hn (by rintro _ ⟨x,rfl⟩; exact hf x)
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt hn (show sInf (Set.range F) <
    2*sInf (Set.range F) by linarith)
  refine ⟨z,fun x => hz.le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact csInf_le ⟨1,by rintro _ ⟨y,rfl⟩; exact hf y⟩ (Set.mem_range_self x)

private theorem difference (hR : 1 ≤ R) (θ x z : Source n) :
    weight R 1 θ (x-z) ≤ weight R 1 θ x + weight R 1 θ z := by
  have hr := zero_lt_one.trans_le hR
  simp only [weight,div_one,inner_sub_left,TubeGeometry.sub]
  have h := div_le_div_of_nonneg_right (abs_sub ⟪x,θ⟫ ⟪z,θ⟫) hr.le
  rw [add_div] at h
  linarith only [h,norm_sub_le (transverse θ x) (transverse θ z)]

theorem short (hR : 1 ≤ R) (hH : 1 ≤ H) (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hclose : ‖θ-φ‖ ≤ 1) (ha : H ≤ 1+R*‖θ-φ‖) (Y : Source n) :
    ∃ z, ∀ x, weight (R/H) 1 θ (x-z) ≤
      19 * (weight R 1 θ x * weight R 1 φ (Y-x)) := by
  let F := fun x => weight R 1 θ x * weight R 1 φ (Y-x)
  have hr := zero_lt_one.trans_le hR
  have hh := zero_lt_one.trans_le hH
  have hf (x) : weight R 1 θ x ≤ F x :=
    le_mul_of_one_le_right (zero_le_one.trans (one_le hR le_rfl θ x)) (one_le hR le_rfl φ _)
  have hg (x) : weight R 1 φ (Y-x) ≤ F x :=
    le_mul_of_one_le_left (zero_le_one.trans (one_le hR le_rfl φ _)) (one_le hR le_rfl θ x)
  have hu (x) := (one_le hR le_rfl θ x).trans (hf x)
  obtain ⟨z,hz⟩ := near F hu
  refine ⟨z,fun x => ?_⟩
  have h1 : weight R 1 θ (x-z) ≤ 3*F x :=
    (difference hR θ x z).trans ((add_le_add (hf x) (hf z)).trans (by linarith only [hz x]))
  have h2 : weight R 1 φ (x-z) ≤ 3*F x := by
    rw [show x-z = (Y-z)-(Y-x) by abel]
    exact (difference hR φ _ _).trans ((add_le_add (hg z) (hg x)).trans (by linarith only [hz x]))
  have hb := (components hR θ (x-z)).2.trans h1
  have hc := (components hR φ (x-z)).2.trans h2
  have hd : |⟪x-z,θ⟫|/R ≤ 3*F x :=
    (div_le_iff₀' hr).mpr ((components hR θ (x-z)).1.trans (mul_le_mul_of_nonneg_left h1 hr.le))
  have he := angle hθ hφ hclose (x-z)
  have hs : |⟪x-z,θ⟫|/(R/H) ≤ |⟪x-z,θ⟫|/R + |⟪x-z,θ⟫| * ‖θ-φ‖ := by
    rw [div_div_eq_mul_div]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hr.le).trans_eq ?_
    field_simp
    ring
  rw [weight,div_one]
  change 1 + _ + _ ≤ 19 * F x
  linarith only [hu x,hs,he,hb,hc,hd]

end
end SedenionicHopf.TubeCross
