import SedenionicHopf.DensityUniqueness

/-!
# The same complex density constraints from any two marked blocks

For every unit source, including both critical strata, each of the three
18-expectation data sets has precisely the same positive trace-one complex
matrix solutions as the full 27-expectation data set. The result uses the
actual finite coordinate observables and does not impose a real-state or
pure-state hypothesis on the unknown density matrix.
-/
namespace SedenionicHopf
namespace DensityFaces
open Matrix MatrixWitness QuantumSupport FiniteMeasurements WitnessKernels DensityUniqueness
open scoped Matrix BigOperators ComplexOrder
noncomputable section

/-- Equality of complex kernels gives equality of the matrix support conditions. -/
theorem kernel_support_iff (M N : Mat16)
    (hker : complexKernel M=complexKernel N) (R : CMat) :
    complexify M*R=0 ↔ complexify N*R=0 := by
  rw [range_in_kernel_iff,range_in_kernel_iff]
  change (∀ x : C16, R *ᵥ x ∈ complexKernel M) ↔
    (∀ x : C16, R *ᵥ x ∈ complexKernel N)
  rw [hker]

private theorem finite_face_iff (s : State) (hs : IsUnitSource s)
    (J : Finset (Fin 3)) (M : Mat16)
    (hsel : selectedWitness J s=complexify M)
    (hker : complexKernel M=complexKernel (W3 s))
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ J, ∀ i : Fin 9, expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ (∀ j ∈ (Finset.univ : Finset (Fin 3)), ∀ i : Fin 9,
        expect R (obs j (basisDir i))=toDir (target j s) i) := by
  rw [finite_exact_support J s hs R hR ht,
    finite_exact_support Finset.univ s hs R hR ht,hsel,selectedWitness_all]
  exact kernel_support_iff M (W3 s) hker R

/-- Blocks zero and one define the same set of admissible complex density
matrices as the full triple, without a regularity assumption. -/
theorem pair01_triple_finite_iff (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({0,1} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ (∀ j : Fin 3, ∀ i : Fin 9,
        expect R (obs j (basisDir i))=toDir (target j s) i) := by
  simpa using finite_face_iff s hs {0,1} (W2 s) (selectedWitness_pair01 s)
    (pair_triple_complex_kernel s hs) R hR ht

/-- Blocks one and two give the same finite-measurement constraints. -/
theorem pair12_triple_finite_iff (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({1,2} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ (∀ j : Fin 3, ∀ i : Fin 9,
        expect R (obs j (basisDir i))=toDir (target j s) i) := by
  simpa using finite_face_iff s hs {1,2} ((1-K1 s)+(1-K2 s)) (selectedWitness_pair12 s)
    (pair12_triple_complex_kernel s hs) R hR ht

/-- Blocks two and zero give the same finite-measurement constraints. -/
theorem pair20_triple_finite_iff (s : State) (hs : IsUnitSource s)
    (R : CMat) (hR : R.PosSemidef) (ht : Matrix.trace R=1) :
    (∀ j ∈ ({2,0} : Finset (Fin 3)), ∀ i : Fin 9,
      expect R (obs j (basisDir i))=toDir (target j s) i)
      ↔ (∀ j : Fin 3, ∀ i : Fin 9,
        expect R (obs j (basisDir i))=toDir (target j s) i) := by
  simpa using finite_face_iff s hs {2,0} ((1-K2 s)+(1-K0 s)) (selectedWitness_pair20 s)
    (pair20_triple_complex_kernel s hs) R hR ht

end
end DensityFaces
end SedenionicHopf
