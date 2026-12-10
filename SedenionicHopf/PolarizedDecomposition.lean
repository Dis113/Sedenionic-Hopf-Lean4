import SedenionicHopf.PolarizedDiagonal

/-!
# Finite decomposition by successive rank-one subtraction

For an idempotent Hermitian integral kernel its diagonal is nonnegative.
Each positive diagonal value yields a normalized holomorphic column.
Subtracting its rank-one kernel preserves idempotence and reduces the
integrated trace by exactly one. Induction on the trace thus gives the
finite holomorphic decomposition needed in Proposition 20.6. Each
residual column stays in any complex submodule containing the original
columns. In particular the lattice automorphy law survives every step.
-/

namespace SedenionicHopf.PolarizedDecomposition

open MeasureTheory EuclideanWirtinger PolarizedKernel PolarizedDiagonal
open PolarizedMultiplier
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section

attribute [local instance] Chapter20MeanDeficit.complexEuclideanMeasurableSpace
  Chapter20MeanDeficit.complexEuclideanBorelSpace

variable {n : ℕ} {S : Set (Source n)} {w : Source n → ℝ}
  {K : Source n → Source n → ℂ}

private def prodTerm (w : Source n → ℝ) (K : Source n → Source n → ℂ)
    (x y z : Source n) : ℂ := (w z : ℂ) * K x z * K z y

private structure Projector (S : Set (Source n)) (w : Source n → ℝ)
    (K : Source n → Source n → ℂ) : Prop where
  symm : ∀ x y, conj (K x y) = K y x
  hol : ∀ y, Differentiable ℂ (fun x => K x y)
  idem : ∀ x y, (∫ z in S, prodTerm w K x y z) = K x y

private theorem prod_integrable (h : Projector S w K) (hb : Bornology.IsBounded S)
    (hw : Continuous w) (x y : Source n) : Integrable (prodTerm w K x y) (volume.restrict S) := by
  have hx : Continuous (fun z => K x z) := by
    simp_rw [← h.symm _ x]
    exact (h.hol x).continuous.star
  have hc : Continuous (prodTerm w K x y) :=
    ((Complex.continuous_ofReal.comp hw).mul hx).mul (h.hol y).continuous
  exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

private theorem diagonal_eq (h : Projector S w K) (p : Source n) :
    K p p = ↑(∫ z in S, w z * ‖K z p‖ ^ 2) := by
  rw [← h.idem p p, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  dsimp only
  rw [prodTerm, mul_assoc, ← h.symm z p, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

private theorem diagonal_nonneg (h : Projector S w K) (hw : ∀ z, 0 ≤ w z) (p : Source n) :
    0 ≤ (K p p).re := by
  rw [diagonal_eq h, Complex.ofReal_re]
  exact integral_nonneg (fun z => mul_nonneg (hw z) (sq_nonneg _))

private def residual (K : Source n → Source n → ℂ) (p : Source n)
    (x y : Source n) : ℂ := K x y - K x p * K p y / K p p

private theorem residual_projector (h : Projector S w K) (hb : Bornology.IsBounded S)
    (hw : Continuous w) {p : Source n} (hp : 0 < (K p p).re) :
    Projector S w (residual K p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [residual, map_sub, map_div₀, map_mul, h.symm]
    ring
  · intro y
    simp only [residual, div_eq_mul_inv]
    exact (h.hol y).sub (((h.hol p).mul_const (K p y)).mul_const _)
  · intro x y
    have hpp : K p p ≠ 0 := fun hz => hp.ne' (by rw [hz]; rfl)
    let a := K p y / K p p
    let b := K x p / K p p
    have he (z : Source n) : prodTerm w (residual K p) x y z =
        (prodTerm w K x y z - a * prodTerm w K x p z) -
          b * (prodTerm w K p y z - a * prodTerm w K p p z) := by
      unfold prodTerm residual a b
      ring
    have hi := prod_integrable h hb hw
    simp_rw [he]
    rw [integral_sub ((hi x y).sub' ((hi x p).const_mul a))
        (((hi p y).sub' ((hi p p).const_mul a)).const_mul b),
      integral_sub (hi x y) ((hi x p).const_mul _), integral_const_mul,
      integral_const_mul, integral_sub (hi p y) ((hi p p).const_mul _), integral_const_mul,
      h.idem, h.idem, h.idem, h.idem]
    unfold residual a b
    rw [div_mul_cancel₀ _ hpp]
    ring

private def column (K : Source n → Source n → ℂ) (p x : Source n) : ℂ :=
  K x p / (Real.sqrt (K p p).re : ℂ)

private theorem column_mass (h : Projector S w K) {p : Source n} (hp : 0 < (K p p).re) :
    (∫ z in S, w z * ‖column K p z‖ ^ 2) = 1 := by
  have he : (∫ z in S, w z * ‖K z p‖ ^ 2) = (K p p).re := by
    exact (congrArg Complex.re (diagonal_eq h p)).symm
  simp only [column, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hp.le, ← mul_div_assoc]
  rw [integral_div, he, div_self hp.ne']

private theorem residual_diagonal (h : Projector S w K) {p : Source n} (hp : 0 < (K p p).re)
    (z : Source n) : (residual K p z z).re = (K z z).re - ‖column K p z‖ ^ 2 := by
  have he : K p p = ((K p p).re : ℂ) := by
    rw [diagonal_eq h p, Complex.ofReal_re]
  rw [residual, ← h.symm z p, Complex.mul_conj, he, ← Complex.ofReal_div,
    Complex.sub_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, column, norm_div, div_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le]

private theorem peel_trace (h : Projector S w K)
    (ht : Integrable (fun z => w z * (K z z).re) (volume.restrict S))
    {p : Source n} (hp : 0 < (K p p).re) :
    Integrable (fun z => w z * (residual K p z z).re) (volume.restrict S) ∧
      (∫ z in S, w z * (residual K p z z).re) = (∫ z in S, w z * (K z z).re) - 1 := by
  have hc := column_mass h hp
  have hi : Integrable (fun z => w z * ‖column K p z‖ ^ 2) (volume.restrict S) :=
    by
      by_contra hn
      exact one_ne_zero (hc.symm.trans (integral_undef hn))
  simp_rw [residual_diagonal h hp, mul_sub]
  exact ⟨ht.sub' hi, by rw [integral_sub ht hi, hc]⟩

private theorem decompose (P : Submodule ℂ (Source n → ℂ)) (hb : Bornology.IsBounded S) (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) (m : ℕ) (h : Projector S w K)
    (ht : Integrable (fun z => w z * (K z z).re) (volume.restrict S))
    (hm : (∫ z in S, w z * (K z z).re) = m) (hP : ∀ y, (fun z => K z y) ∈ P) :
    ∃ F : Fin m → Source n → ℂ, (∀ j, Differentiable ℂ (F j)) ∧
      (∀ z, (K z z).re = ∑ j, ‖F j z‖ ^ 2) ∧
      (∀ j, (∫ z in S, w z * ‖F j z‖ ^ 2) = 1) ∧ ∀ j, F j ∈ P := by
  induction m generalizing K with
  | zero =>
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun p => ?_, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine le_antisymm (le_of_not_gt fun hp => ?_) (diagonal_nonneg h hw0 p)
    have hR := residual_projector h hb hw hp
    have hnn : 0 ≤ ∫ z in S, w z * (residual K p z z).re :=
      integral_nonneg (fun z => mul_nonneg (hw0 z) (diagonal_nonneg hR hw0 z))
    rw [(peel_trace h ht hp).2, hm] at hnn
    norm_num at hnn
  | succ m ih =>
    obtain ⟨p, hp⟩ : ∃ p, 0 < (K p p).re := by
      by_contra! hno
      have hz (z) : (K z z).re = 0 := le_antisymm (hno z) (diagonal_nonneg h hw0 z)
      simp only [hz, mul_zero, integral_zero] at hm
      exact (show 0 < ((m + 1 : ℕ) : ℝ) by positivity).ne hm
    have hR := residual_projector h hb hw hp
    obtain ⟨hi, hi'⟩ := peel_trace h ht hp
    rw [hm, Nat.cast_succ, add_sub_cancel_right] at hi'
    have hres (y : Source n) : (fun z => residual K p z y) ∈ P := by
      have he : (fun z => residual K p z y) =
          (fun z => K z y) - (K p y / K p p) • (fun z => K z p) := by
        funext z
        simp only [residual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      exact P.sub_mem (hP y) (P.smul_mem _ (hP p))
    obtain ⟨F, hF, hsum, hmass, hmem⟩ := ih hR hi hi' hres
    refine ⟨Fin.cons (column K p) F, ?_, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, column, div_eq_mul_inv]
        exact (h.hol p).mul_const _
      | succ i => simpa only [Fin.cons_succ] using hF i
    · intro z
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hsum, residual_diagonal h hp]
      ring
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using column_mass h hp
      | succ i => simpa only [Fin.cons_succ] using hmass i
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, show column K p = (Real.sqrt (K p p).re : ℂ)⁻¹ •
          (fun z => K z p) by funext z; simp [column, div_eq_inv_mul]]
        exact P.smul_mem _ (hP p)
      | succ i => simpa only [Fin.cons_succ] using hmem i

private theorem decomposition_in (P : Submodule ℂ (Source n → ℂ))
    (hP : ∀ y, (fun z => K z y) ∈ P) (hb : Bornology.IsBounded S)
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (hs : ∀ x y, conj (K x y) = K y x)
    (hd : ∀ y, Differentiable ℂ (fun x => K x y))
    (hi : ∀ x y, (∫ z in S, (w z : ℂ) * K x z * K z y) = K x y)
    {m : ℕ} (hm : 0 < m) (ht : (∫ z in S, w z * (K z z).re) = m) :
    ∃ F : Source n → Source m, Differentiable ℂ F ∧
      (∀ z, (K z z).re = ‖F z‖ ^ 2) ∧
      (∀ j : Fin m, (∫ z in S, w z * ‖F z j‖ ^ 2) = 1) ∧ ∀ j, (fun z => F z j) ∈ P := by
  have h : Projector S w K := ⟨hs, hd, hi⟩
  have hint : Integrable (fun z => w z * (K z z).re) (volume.restrict S) := by
    by_contra hn
    exact (show (m : ℝ) ≠ 0 by positivity) (ht.symm.trans (integral_undef hn))
  obtain ⟨G, hG, hsum, hmass, hP'⟩ := decompose P hb hw hw0 m h hint ht hP
  let F : Source n → Source m := fun z =>
    (WithLp.equiv 2 (Fin m → ℂ)).symm fun j => G j z
  refine ⟨F, (differentiable_piLp 2).mpr hG, fun z => ?_, hmass, hP'⟩
  rw [PiLp.norm_sq_eq_of_L2 _ (F z)]
  exact hsum z

/-- An idempotent Hermitian kernel of positive integer trace gives exactly
that many normalized holomorphic sections. -/
theorem decomposition_of_trace (hb : Bornology.IsBounded S)
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (hs : ∀ x y, conj (K x y) = K y x)
    (hd : ∀ y, Differentiable ℂ (fun x => K x y))
    (hi : ∀ x y, (∫ z in S, (w z : ℂ) * K x z * K z y) = K x y)
    {m : ℕ} (hm : 0 < m) (ht : (∫ z in S, w z * (K z z).re) = m) :
    ∃ F : Source n → Source m, Differentiable ℂ F ∧
      (∀ z, (K z z).re = ‖F z‖ ^ 2) ∧
      ∀ j : Fin m, (∫ z in S, w z * ‖F z j‖ ^ 2) = 1 := by
  obtain ⟨F, hF, he, hm', _⟩ :=
    decomposition_in (K := K) ⊤ (fun _ => Submodule.mem_top) hb hw hw0 hs hd hi hm ht
  exact ⟨F, hF, he, hm'⟩

private theorem kernel_decomposition_in {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {b : Basis ι ℝ (Source n)} {B : ι → ι → ℤ}
    (hq : 0 < q) (hb : Bornology.IsBounded S)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1)
    (hd : ∀ y, Differentiable ℂ (fun x => kernel n q b B x y))
    (hi : ∀ x y, (∫ z in S, (Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) : ℂ) *
      kernel n q b B x z * kernel n q b B z y) = kernel n q b B x y)
    (P : Submodule ℂ (Source n → ℂ)) (hP : ∀ y, (fun z => kernel n q b B z y) ∈ P) :
    ∃ F : Source n → Source (q ^ n), Differentiable ℂ F ∧
      (∀ z, (kernel n q b B z z).re = ‖F z‖ ^ 2) ∧
      (∀ j : Fin (q ^ n), (∫ z in S, Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * ‖F z j‖ ^ 2) = 1) ∧
      ∀ j, (fun z => F z j) ∈ P := by
  let w : Source n → ℝ := fun z => Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2)
  have he (z : Source n) : w z * (kernel n q b B z z).re =
      (q : ℝ)^n * normalizedDiagonal n q b B z := by
    rw [← weighted_diagonal_re n hq b B]
  have htrace : (∫ z in S, w z * (kernel n q b B z z).re) = ((q ^ n : ℕ) : ℝ) := by
    simp_rw [he, integral_const_mul, ht, mul_one, Nat.cast_pow]
  exact decomposition_in (K := kernel n q b B) (w := w) P hP hb (by unfold w; fun_prop)
    (fun z => (Real.exp_pos _).le) (fun x y => kernel_hermitian n q b B y x) hd hi
    (pow_pos hq _) htrace

/-- The finite decomposition follows from holomorphy and idempotence on
the bounded cell once the trace of the normalized diagonal is one. -/
theorem of_idempotent {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {b : Basis ι ℝ (Source n)} {B : ι → ι → ℤ}
    (hq : 0 < q) (hb : Bornology.IsBounded S)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1)
    (hd : ∀ y, Differentiable ℂ (fun x => kernel n q b B x y))
    (hi : ∀ x y, (∫ z in S, (Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) : ℂ) *
      kernel n q b B x z * kernel n q b B z y) = kernel n q b B x y) :
    HasDecomposition q b B S := by
  obtain ⟨F, hF, he, hm, _⟩ :=
    kernel_decomposition_in hq hb ht hd hi ⊤ (fun _ => Submodule.mem_top)
  exact ⟨q ^ n, F, hF, he, hm⟩

/-- In the polarized case, every homogeneous coordinate transforms by the
same multiplier. This retains the period data in the actual vector lift. -/
theorem automorphic_decomposition {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {b : Basis ι ℝ (Source n)} {B : ι → ι → ℤ}
    (hq : 0 < q) (hb : Bornology.IsBounded S)
    (ht : (∫ z in S, normalizedDiagonal n q b B z) = 1)
    (hd : ∀ y, Differentiable ℂ (fun x => kernel n q b B x y))
    (hi : ∀ x y, (∫ z in S, (Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) : ℂ) *
      kernel n q b B x z * kernel n q b B z y) = kernel n q b B x y)
    (hB : ∀ i j, (⟪b j, b i⟫_ℂ).im = B i j) :
    ∃ F : Source n → Source (q ^ n), Differentiable ℂ F ∧
      (∀ z, (kernel n q b B z z).re = ‖F z‖ ^ 2) ∧
      (∀ j : Fin (q ^ n), (∫ z in S, Real.exp (-π * (q : ℝ) * ‖z‖ ^ 2) * ‖F z j‖ ^ 2) = 1) ∧
      ∀ r z, F (z + point b r) = multiplier q b B r z • F z := by
  let P : Submodule ℂ (Source n → ℂ) :=
    { carrier := {f | ∀ r z, f (z + point b r) = multiplier q b B r z * f z}
      zero_mem' := by intro r z; simp
      add_mem' := by
        intro f g hf hg r z
        simp only [Pi.add_apply, hf r z, hg r z, mul_add]
      smul_mem' := by
        intro a f hf r z
        simp only [Pi.smul_apply, smul_eq_mul, hf r z]
        ring }
  have hP (y : Source n) : (fun z => kernel n q b B z y) ∈ P :=
    fun r z => kernel_translate n q hB z y r
  obtain ⟨F, hF, he, hm, hmem⟩ := kernel_decomposition_in hq hb ht hd hi P hP
  refine ⟨F, hF, he, hm, fun r z => ?_⟩
  ext j
  exact hmem j r z

end

end SedenionicHopf.PolarizedDecomposition
