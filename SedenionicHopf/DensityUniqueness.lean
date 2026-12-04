import SedenionicHopf.FiniteMeasurements
import SedenionicHopf.WitnessKernels

/-!
# Uniqueness among all complex density matrices on the regular locus

The support theorem and the one-dimensional complex kernel imply that the
27 specified expectations, or any of the three 18-expectation pairs, determine
the real-source rank-one projection among all complex positive trace-one
matrices. No real-state or pure-state hypothesis is imposed on the unknown.
-/
namespace SedenionicHopf
namespace DensityUniqueness
open Matrix MatrixWitness MatrixBridge QuantumSupport FiniteMeasurements WitnessKernels Module
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

/-- A trace-one Hermitian matrix supported on a normalized complex line is
its orthogonal rank-one projection. -/
theorem normalized_line_unique {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℂ) (M : Matrix n n ℂ)
    (hu : star u ⬝ᵥ u=1) (hM : M.IsHermitian) (ht : M.trace=1)
    (hcol : ∀ j, Mᵀ j ∈ Submodule.span ℂ {u}) :
    M=Matrix.vecMulVec u (star u) := by
  classical
  choose a ha using (fun j => (Submodule.mem_span_singleton).mp (hcol j))
  have he : ∀ i j, M i j=a j*u i := by
    intro i j
    have h := congrFun (ha j) i
    simpa only [Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply] using h.symm
  have htrace : ∑ i, a i*u i=1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,he] using ht
  have hstartrace : ∑ i, star (a i*u i)=1 := by
    simpa only [star_sum,star_one] using congrArg star htrace
  have hh : ∀ i j, a j*u i=star (a i*u j) := by
    intro i j
    simpa only [he] using (hM.apply i j).symm
  change ∑ i, star (u i)*u i=1 at hu
  have hc : ∀ j, a j=star (u j) := by
    intro j
    calc
      a j = a j*(∑ i, star (u i)*u i) := by rw [hu,mul_one]
      _ = ∑ i, star (u i)*(a j*u i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, star (u i)*star (a i*u j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hh i j]
      _ = star (u j)*(∑ i, star (a i*u i)) := by
        simp only [Finset.mul_sum,StarMul.star_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = star (u j) := by rw [hstartrace,mul_one]
  ext i j
  change M i j=u i*star (u j)
  rw [he,hc]
  ring

/-- The real source in the coordinate ordering of the Clifford matrices,
viewed as a complex vector. -/
def sourceVector (s : State) : C16 := fun i => (coordinates s i : ℂ)

/-- The rank-one source density, written in the fixed ambient basis. -/
def sourceDensity (s : State) : CMat :=
  Matrix.vecMulVec (sourceVector s) (star (sourceVector s))

theorem sourceVector_normalized (s : State) (hs : IsUnitSource s) :
    star (sourceVector s) ⬝ᵥ sourceVector s=1 := by
  have hr : ∑ i, coordinates s i*coordinates s i=1 :=
    (coordinates_sq s).trans hs
  have hc : ∑ i, ((coordinates s i*coordinates s i : ℝ) : ℂ)=1 := by
    exact_mod_cast hr
  simpa [sourceVector,dotProduct] using hc

theorem sourceVector_ne_zero (s : State) (hs : IsUnitSource s) :
    sourceVector s≠0 := by
  intro h
  have hn := sourceVector_normalized s hs
  rw [h] at hn
  simpa using hn

theorem sourceDensity_psd (s : State) : (sourceDensity s).PosSemidef := by
  rw [sourceDensity,Matrix.vecMulVec_eq (Fin 1),← Matrix.conjTranspose_replicateCol]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem sourceDensity_trace (s : State) (hs : IsUnitSource s) :
    Matrix.trace (sourceDensity s)=1 := by
  simpa [sourceDensity,Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec,dotProduct,mul_comm]
    using sourceVector_normalized s hs

theorem sourceVector_in_kernel (s : State) (hs : IsUnitSource s) :
    sourceVector s ∈ complexKernel (W3 s) := by
  have hPSD := real_psd_of_complexify _ (W3_complex_psd s hs)
  have he : eval (W3 s) s=0 :=
    (matrix_zero_iff s s hs hs).mpr ⟨rfl,rfl,rfl⟩
  have hr : coordinates s ∈ realKernel (W3 s) := by
    rw [mem_realKernel]
    apply (hPSD.dotProduct_mulVec_zero_iff (coordinates s)).mp
    simpa [eval] using he
  rw [complex_kernel_parts]
  constructor
  · simpa [sourceVector] using hr
  · change (0 : R16) ∈ realKernel (W3 s)
    exact (realKernel (W3 s)).zero_mem

/-- The regular complex witness kernel is the line of the source vector. -/
theorem regular_kernel_span (s : State) (hs : IsUnitSource s) (ha : 0<A s) :
    complexKernel (W3 s)=Submodule.span ℂ {sourceVector s} := by
  have hle : Submodule.span ℂ {sourceVector s}≤complexKernel (W3 s) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (sourceVector_in_kernel s hs)
  have hdim : finrank ℂ (Submodule.span ℂ {sourceVector s})=
      finrank ℂ (complexKernel (W3 s)) := by
    rw [finrank_span_singleton (sourceVector_ne_zero s hs),triple_complex_dim_regular s hs ha]
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

theorem sourceDensity_supported (M : Mat16) (s : State)
    (hu : sourceVector s ∈ complexKernel M) :
    complexify M*sourceDensity s=0 := by
  rw [mem_complexKernel] at hu
  rw [sourceDensity,Matrix.vecMulVec_eq (Fin 1),← Matrix.mul_assoc,
    ← Matrix.replicateCol_mulVec,hu,Matrix.replicateCol_zero,Matrix.zero_mul]

/-- Only Hermitian symmetry and trace one remain necessary after support
has been restricted to the regular one-dimensional kernel. -/
theorem regular_support_unique (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (M : Mat16) (hker : complexKernel M=complexKernel (W3 s))
    (R : CMat) (hR : R.IsHermitian) (ht : Matrix.trace R=1)
    (hMR : complexify M*R=0) : R=sourceDensity s := by
  apply normalized_line_unique (sourceVector s) R (sourceVector_normalized s hs) hR ht
  intro j
  have hc : Rᵀ j ∈ complexKernel M := by
    rw [mem_complexKernel,← Matrix.mulVec_single_one R j,Matrix.mulVec_mulVec,hMR]
    simp <;> rfl
  rw [hker,regular_kernel_span s hs ha] at hc
  exact hc

theorem selectedWitness_pair12 (s : State) :
    selectedWitness ({1,2} : Finset (Fin 3)) s=complexify ((1-K1 s)+(1-K2 s)) := by
  rw [selectedWitness,Finset.sum_insert (by decide : (1:Fin 3) ∉ ({2}:Finset (Fin 3))),
    Finset.sum_singleton]
  change (1-complexify (K1 s))+(1-complexify (K2 s))=_
  simp only [complexify,map_add,map_sub,map_one]

theorem selectedWitness_pair20 (s : State) :
    selectedWitness ({2,0} : Finset (Fin 3)) s=complexify ((1-K2 s)+(1-K0 s)) := by
  rw [selectedWitness,Finset.sum_insert (by decide : (2:Fin 3) ∉ ({0}:Finset (Fin 3))),
    Finset.sum_singleton]
  change (1-complexify (K2 s))+(1-complexify (K0 s))=_
  simp only [complexify,map_add,map_sub,map_one]

private theorem regular_finite_iff (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (J : Finset (Fin 3)) (M : Mat16)
    (hsel : selectedWitness J s=complexify M)
    (hker : complexKernel M=complexKernel (W3 s))
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ J, ∀ i : Fin 9, expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ R=sourceDensity s := by
  rw [finite_exact_support J s hs R hR ht,hsel]
  constructor
  · exact regular_support_unique s hs ha M hker R hR.isHermitian ht
  · rintro rfl
    apply sourceDensity_supported M s
    rw [hker]
    exact sourceVector_in_kernel s hs

/-- All 27 specified coordinate expectations uniquely identify the real
source projection among arbitrary complex density matrices. -/
theorem regular_triple_unique (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j : Fin 3, ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i) ↔ R=sourceDensity s := by
  simpa using regular_finite_iff s hs ha Finset.univ (W3 s)
    (selectedWitness_all s) rfl R hR ht

/-- The 18 expectations in blocks zero and one are sufficient. -/
theorem regular_pair01_unique (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({0,1} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i) ↔ R=sourceDensity s :=
  regular_finite_iff s hs ha {0,1} (W2 s) (selectedWitness_pair01 s)
    (pair_triple_complex_kernel s hs) R hR ht

/-- The 18 expectations in blocks one and two are sufficient. -/
theorem regular_pair12_unique (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({1,2} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i) ↔ R=sourceDensity s :=
  regular_finite_iff s hs ha {1,2} ((1-K1 s)+(1-K2 s)) (selectedWitness_pair12 s)
    (pair12_triple_complex_kernel s hs) R hR ht

/-- The 18 expectations in blocks two and zero are sufficient. -/
theorem regular_pair20_unique (s : State) (hs : IsUnitSource s) (ha : 0<A s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({2,0} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i) ↔ R=sourceDensity s :=
  regular_finite_iff s hs ha {2,0} ((1-K2 s)+(1-K0 s)) (selectedWitness_pair20 s)
    (pair20_triple_complex_kernel s hs) R hR ht

end
end DensityUniqueness
end SedenionicHopf
