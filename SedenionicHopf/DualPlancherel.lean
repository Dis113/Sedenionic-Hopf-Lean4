import SedenionicHopf.WindowDerivatives
import SedenionicHopf.WindowSymbol
import SedenionicHopf.WindowNorm

/-!
# A scale-uniform weighted Plancherel bound

A common integrable majorant for scaled derivatives of a real symbol
controls the polynomial moments of its Fourier transform. We only need
the symbol itself and the pure derivatives of the highest order along
the vectors of a real orthonormal basis.
-/

namespace SedenionicHopf.DualPlancherel

open MeasureTheory EuclideanWirtinger WindowDerivatives Complex
open scoped Real FourierTransform ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {f : Source n → ℝ}

private def F (f : Source n → ℝ) (y : Source n) : ℝ :=
  ‖𝓕 (fun x => (f x : ℂ)) y‖

private theorem pl (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (F f) ∧ Integrable (fun y => F f y ^ 2) ∧
    (∫ y, F f y ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hs : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := ofRealCLM.contDiff.comp hf
  have ht : HasCompactSupport (fun x => (f x : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨ha,hb,hd⟩ := WindowNorm.parseval hs ht
  exact ⟨ha.norm, hb, by simpa only [F, Complex.norm_real] using hd⟩

private theorem first (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (u y : Source n) : |⟪y,u⟫| * F f y ≤ F (fun x => fderiv ℝ f x u) y := by
  let p := fun x => (f x : ℂ)
  have hp : ContDiff ℝ ∞ p := ofRealCLM.contDiff.comp hf
  have hcp : HasCompactSupport p := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable (fderiv ℝ p) :=
    (hp.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
      (hcp.fderiv ℝ)
  have he : (fun x => (↑(fderiv ℝ f x u) : ℂ)) = fun x => fderiv ℝ p x u := by
    funext x
    change _ = fderiv ℝ (ofRealCLM ∘ f) x u
    rw [fderiv_comp x ofRealCLM.differentiableAt (hf.differentiable (by simp) x),
      ContinuousLinearMap.fderiv]
    rfl
  have ht : 𝓕 (fun x => fderiv ℝ p x u) y = (2 * π * I * (⟪y,u⟫ : ℝ)) * 𝓕 p y := by
    rw [← Real.fourierIntegral_continuousLinearMap_apply hi,
      Real.fourierIntegral_fderiv (hp.continuous.integrable_of_hasCompactSupport hcp)
        (hp.differentiable (by simp)) hi, VectorFourier.fourierSMulRight_apply]
    simp only [ContinuousLinearMap.neg_apply, show (innerSL ℝ) y u = ⟪y,u⟫ by rfl,
      real_smul, smul_eq_mul, ofReal_neg]
    ring
  unfold F
  rw [he, ht, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])) (norm_nonneg _)

private theorem direction (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (u : Source n) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    let d := Ds (List.replicate k u) f
    ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧
      (∀ (i : ℕ) x, ‖iteratedFDeriv ℝ i d x‖ ≤ ‖iteratedFDeriv ℝ (i + k) f x‖) ∧
      (∀ y, |⟪y,u⟫| ^ k * F f y ≤ F d y) := by
  induction k with
  | zero => exact ⟨hf,hc,fun _ _ => le_rfl,fun y => by simp⟩
  | succ k ih =>
    obtain ⟨hd,ht,hb,hv⟩ := ih
    rw [List.replicate_succ, Ds_cons]
    have h := (contDiff_infty_iff_fderiv.mp hd).2
    refine ⟨h.clm_apply contDiff_const, ht.fderiv_apply ℝ u, fun i x => ?_, fun y => ?_⟩
    · refine (norm_iteratedFDeriv_clm_apply_const h.contDiffAt
        (by exact_mod_cast le_top)).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
      rw [norm_iteratedFDeriv_fderiv, show i + (k + 1) = i + 1 + k by omega]
      exact hb (i + 1) x
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)).trans (first hd ht u y)

private def energy (f : Source n → ℝ) (A R : ℝ) (k : ℕ) (u y : Source n) : ℝ :=
  (A / R ^ k) ^ 2 * F (Ds (List.replicate k u) f) y ^ 2

private theorem energy_le (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    {g : Source n → ℝ} (hg : Integrable g)
    (k : ℕ) (hk : ∀ x, (A * ‖iteratedFDeriv ℝ k f x‖) ^ 2 ≤ R ^ (2*k) * g x)
    (u : Source n) (hu : ‖u‖ ≤ 1) :
    Integrable (energy f A R k u) ∧ (∫ y, energy f A R k u y) ≤ ∫ x, g x ∧
    ∀ y, (A * (|⟪y,u⟫| / R) ^ k * F f y) ^ 2 ≤ energy f A R k u y := by
  obtain ⟨hd,ht,hb,hv⟩ := direction hf hc u hu k
  obtain ⟨_,hi,he⟩ := pl hd ht
  refine ⟨hi.const_mul _, ?_, fun y => ?_⟩
  · unfold energy
    rw [integral_const_mul, he, ← integral_const_mul]
    have hi' : Integrable (fun x => ‖Ds (List.replicate k u) f x‖ ^ 2) :=
      (hd.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (ht.norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
    apply integral_mono (hi'.const_mul _) hg
    intro x
    have hx := hb 0 x
    rw [norm_iteratedFDeriv_zero, zero_add] at hx
    change (A / R ^ k) ^ 2 * ‖Ds (List.replicate k u) f x‖ ^ 2 ≤ _
    rw [← mul_pow, div_mul_eq_mul_div, div_pow, div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx hA) 2).trans ?_
    rw [← pow_mul, Nat.mul_comm k, mul_comm (g x)]
    exact hk x
  · unfold energy
    rw [← mul_pow, div_pow, show A * (|⟪y,u⟫| ^ k / R ^ k) * F f y =
      A / R ^ k * (|⟪y,u⟫| ^ k * F f y) by ring]
    have hy : 0 ≤ F f y := norm_nonneg _
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hv y) (by positivity)) 2

section Basis

variable {ι : Type} [Fintype ι]

private def dir (e : OrthonormalBasis ι ℝ (Source n)) : Option ι → Source n
  | none => 0
  | some i => e i

private def order (m : ℕ) : Option ι → ℕ
  | none => 0
  | some _ => m

/-- The extra index covers small frequencies, including the case of
an empty orthonormal basis. -/
private theorem control (e : OrthonormalBasis ι ℝ (Source n)) (m : ℕ)
    {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (y : Source n) :
    ∃ j : Option ι, (1 + (‖y‖ + b) / R) ^ m ≤
      ((Fintype.card ι : ℝ) + 1) ^ m *
        ((1 + b / R) ^ m * (|⟪y,dir e j⟫| / R) ^ order m j) := by
  classical
  let p : Option ι → ℝ := fun j => j.elim 1 (fun i => |⟪y,e i⟫| / R)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have h1 : 1 ≤ p j := hj none (Finset.mem_univ _)
  have hn : ‖y‖ / R ≤ Fintype.card ι * p j := by
    rw [div_le_iff₀ hR]
    calc
      ‖y‖ = ‖∑ i, ⟪e i, y⟫ • e i‖ := congrArg norm (e.sum_repr' y).symm
      _ ≤ ∑ i, ‖⟪e i, y⟫ • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, p j * R := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, real_inner_comm]
        exact (div_le_iff₀ hR).mp (hj (some i) (Finset.mem_univ _))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hc : p j ≤ (1 + b / R) * p j :=
    le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_right (by positivity))
  have hw : 1 + (‖y‖ + b) / R ≤
      ((Fintype.card ι : ℝ) + 1) * ((1 + b / R) * p j) := by
    have h1' := le_mul_of_one_le_right (by positivity : 0 ≤ 1 + b / R) h1
    have hn' := hn.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    rw [add_div]
    linarith only [h1', hn']
  refine ⟨j,(pow_le_pow_left₀ (by positivity) hw m).trans_eq ?_⟩
  rw [mul_pow, mul_pow]
  have hp : p j ^ m = (|⟪y,dir e j⟫| / R) ^ order m j := by
    cases j <;> simp [order, p, dir]
  rw [hp]

end Basis

/-- A scaled pointwise majorant for the squared derivatives gives a
weighted Fourier estimate with one constant for every scale and shift. -/
theorem moment (n m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {R b : ℝ}, 1 ≤ R → 0 ≤ b →
    ∀ (f : Source n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ (g : Source n → ℝ), Integrable g → (∀ x, 0 ≤ g x) →
    (∀ (k : ℕ), k ≤ m → ∀ x,
      ((1 + b / R) ^ m * ‖iteratedFDeriv ℝ k f x‖) ^ 2 ≤ R ^ (2*k) * g x) →
    Integrable (fun y : Source n =>
      ‖𝓕 (fun x => (f x : ℂ)) y‖ ^ 2 * (1 + (‖y‖ + b) / R) ^ (2*m)) ∧
      (∫ y : Source n, ‖𝓕 (fun x => (f x : ℂ)) y‖ ^ 2 * (1 + (‖y‖ + b) / R) ^ (2*m)) ≤
        C * ∫ x, g x := by
  classical
  let d := Module.finrank ℝ (Source n)
  let e : OrthonormalBasis (Fin d) ℝ (Source n) := stdOrthonormalBasis ℝ (Source n)
  let Z := ((Fintype.card (Fin d) : ℝ) + 1) ^ m
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z ^ 2 * Fintype.card (Option (Fin d)), by positivity, ?_⟩
  intro R b hR hb f hf hc g hg _ hk
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let A := (1 + b / R) ^ m
  have hA : 0 ≤ A := by unfold A; positivity
  let E := fun j : Option (Fin d) => energy f A R (order m j) (dir e j)
  have he (j : Option (Fin d)) : Integrable (E j) ∧ (∫ y, E j y) ≤ ∫ x, g x ∧
      ∀ y, (A * (|⟪y,dir e j⟫| / R) ^ order m j * F f y) ^ 2 ≤ E j y := by
    exact energy_le hf hc hA hr hg (order m j) (hk _ (by cases j <;> simp [order]))
      (dir e j) (by cases j <;> simp [dir, e.norm_eq_one])
  let w := fun y => F f y ^ 2 * (1 + (‖y‖ + b) / R) ^ (2*m)
  have hw (y) : 0 ≤ w y := by unfold w; positivity
  have ht : Integrable (fun y => Z ^ 2 * ∑ j, E j y) :=
    (integrable_finset_sum Finset.univ (fun j _ => (he j).1)).const_mul _
  have hdom (y) : w y ≤ Z ^ 2 * ∑ j, E j y := by
    obtain ⟨j,hj⟩ := control e m hr hb y
    have hF : 0 ≤ F f y := norm_nonneg _
    have hE (i) : 0 ≤ E i y := by unfold E energy; positivity
    calc
      w y = ((1 + (‖y‖ + b) / R) ^ m * F f y) ^ 2 := by
        unfold w
        rw [Nat.mul_comm 2, pow_mul, mul_pow, mul_comm]
      _ ≤ (Z * (A * (|⟪y,dir e j⟫| / R) ^ order m j) * F f y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hj hF) 2
      _ = Z ^ 2 * (A * (|⟪y,dir e j⟫| / R) ^ order m j * F f y) ^ 2 := by
        rw [mul_assoc Z, mul_pow]
      _ ≤ Z ^ 2 * ∑ i, E i y := mul_le_mul_of_nonneg_left
        (((he j).2.2 y).trans (Finset.single_le_sum (fun i _ => hE i) (Finset.mem_univ j)))
        (sq_nonneg _)
  have hwc : Continuous w :=
    ((pl hf hc).1.pow 2).mul ((continuous_const.add
      ((continuous_id.norm.add continuous_const).div_const _)).pow (2*m))
  have hi : Integrable w := ht.mono' hwc.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_of_nonneg (hw y)).le.trans (hdom y))
  refine ⟨hi, (integral_mono hi ht hdom).trans ?_⟩
  rw [integral_const_mul, integral_finset_sum _ (fun j _ => (he j).1), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ _j : Option (Fin d), ∫ x, g x := Finset.sum_le_sum (fun j _ => (he j).2.1)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end SedenionicHopf.DualPlancherel
