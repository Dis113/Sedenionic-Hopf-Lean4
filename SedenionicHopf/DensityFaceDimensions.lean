import SedenionicHopf.SupportedDensity
import SedenionicHopf.DensityExposed

/-!
# The dimensions 0, 35, 48 of the compatible-state faces

Theorem 6.2 and Corollary 6.3 of Sedenionic Hopf Geometry v4.13.
The dimension is the real dimension of the direction of the actual affine
span in the ambient space of all complex 16 by 16 matrices.

The proof combines the finite-observation support theorem, the independently
proved witness-kernel dimensions, and the general density-matrix geometry.
No reality or purity assumption is imposed on the unknown density matrix.
-/

namespace SedenionicHopf.DensityFaceDimensions

open Matrix Module MatrixWitness QuantumSupport FiniteMeasurements
open WitnessKernels DensityFaces DensityExposed DensityCompression DensityUniqueness
open scoped Matrix ComplexOrder

noncomputable section

/-- The literal 27 measurement constraints define exactly the supported density set. -/
theorem compatible_eq_supported (s : State) (hs : IsUnitSource s) :
    compatibleStates s = supportedDensitySet (complexKernel (W3 s)) := by
  ext R
  change (R.PosSemidef ∧ Matrix.trace R = 1 ∧
      ∀ j : Fin 3, ∀ i : Fin 9,
        expect R (obs j (basisDir i)) = toDir (target j s) i) ↔
    (R.PosSemidef ∧ Matrix.trace R = 1 ∧
      LinearMap.range R.mulVecLin ≤ complexKernel (W3 s))
  apply and_congr_right
  intro hR
  apply and_congr_right
  intro ht
  have hf := finite_exact_support Finset.univ s hs R hR ht
  simp only [Finset.mem_univ, forall_const, selectedWitness_all] at hf
  rw [hf, range_in_kernel_iff]
  constructor
  · intro h x hx
    obtain ⟨v, rfl⟩ := hx
    exact (mem_complexKernel _ _).mpr (h v)
  · intro h v
    exact (mem_complexKernel _ _).mp (h ⟨v, rfl⟩)

theorem witness_kernel_finrank_pos (s : State) (hs : IsUnitSource s) :
    0 < finrank ℂ (complexKernel (W3 s)) := by
  by_cases ha : 0 < A s
  · rw [triple_complex_dim_regular s hs ha]
    norm_num
  · have ha0 : A s = 0 := le_antisymm (le_of_not_gt ha) (A_nonneg s)
    by_cases hw : Vec7.cross s.u s.v = Vec7.zero
    · rw [triple_complex_dim_collinear s hs ha0 hw]
      norm_num
    · rw [triple_complex_dim_noncollinear s hs ha0 hw]
      norm_num

/-- The affine dimension is computed for the literal complex measurement set. -/
theorem compatible_finrank (s : State) (hs : IsUnitSource s) :
    finrank ℝ (affineSpan ℝ (compatibleStates s)).direction =
      finrank ℂ (complexKernel (W3 s)) ^ 2 - 1 := by
  rw [compatible_eq_supported s hs]
  exact supported_density_finrank _ (witness_kernel_finrank_pos s hs)

/-- A regular source gives a zero-dimensional complex density face. -/
theorem compatible_finrank_regular (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) :
    finrank ℝ (affineSpan ℝ (compatibleStates s)).direction = 0 := by
  rw [compatible_finrank s hs, triple_complex_dim_regular s hs ha]
  norm_num

/-- A noncollinear critical source gives a face of real affine dimension 35. -/
theorem compatible_finrank_noncollinear (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v ≠ Vec7.zero) :
    finrank ℝ (affineSpan ℝ (compatibleStates s)).direction = 35 := by
  rw [compatible_finrank s hs, triple_complex_dim_noncollinear s hs ha hw]
  norm_num

/-- A collinear critical source gives a face of real affine dimension 48. -/
theorem compatible_finrank_collinear (s : State) (hs : IsUnitSource s)
    (ha : A s = 0) (hw : Vec7.cross s.u s.v = Vec7.zero) :
    finrank ℝ (affineSpan ℝ (compatibleStates s)).direction = 48 := by
  rw [compatible_finrank s hs, triple_complex_dim_collinear s hs ha hw]
  norm_num

/-- On the regular stratum the entire compatible complex density set is
the singleton consisting of the real-source rank-one projection. -/
theorem compatible_eq_singleton_regular (s : State) (hs : IsUnitSource s)
    (ha : 0 < A s) : compatibleStates s = {sourceDensity s} := by
  ext R
  constructor
  · rintro ⟨hR, ht, hm⟩
    exact (regular_triple_unique s hs ha R hR ht).mp hm
  · rintro rfl
    refine ⟨sourceDensity_psd s, sourceDensity_trace s hs, ?_⟩
    exact (regular_triple_unique s hs ha _ (sourceDensity_psd s)
      (sourceDensity_trace s hs)).mpr rfl

/-- The geometric and affine-dimension assertions of Theorem 6.2,
for the actual set cut out by the 27 finite coordinate observations. -/
theorem compatible_face_and_finrank (s : State) (hs : IsUnitSource s) :
    IsExposed ℝ allDensity (compatibleStates s) ∧
      Convex ℝ (compatibleStates s) ∧
      IsExtreme ℝ allDensity (compatibleStates s) ∧
      finrank ℝ (affineSpan ℝ (compatibleStates s)).direction =
        finrank ℂ (complexKernel (W3 s)) ^ 2 - 1 :=
  ⟨compatibleStates_isExposed s hs, compatibleStates_convex s hs,
    compatibleStates_isExtreme s hs, compatible_finrank s hs⟩

/-- The literal observations of a selected collection of marked blocks. -/
def selectedCompatibleStates (J : Finset (Fin 3)) (s : State) : Set CMat :=
  {R | R.PosSemidef ∧ Matrix.trace R = 1 ∧
    ∀ j ∈ J, ∀ i : Fin 9,
      expect R (obs j (basisDir i)) = toDir (target j s) i}

theorem pair01_eq_compatible (s : State) (hs : IsUnitSource s) :
    selectedCompatibleStates {0, 1} s = compatibleStates s := by
  ext R
  apply and_congr_right
  intro hR
  apply and_congr_right
  intro ht
  exact pair01_triple_finite_iff s hs R hR ht

theorem pair12_eq_compatible (s : State) (hs : IsUnitSource s) :
    selectedCompatibleStates {1, 2} s = compatibleStates s := by
  ext R
  apply and_congr_right
  intro hR
  apply and_congr_right
  intro ht
  exact pair12_triple_finite_iff s hs R hR ht

theorem pair20_eq_compatible (s : State) (hs : IsUnitSource s) :
    selectedCompatibleStates {2, 0} s = compatibleStates s := by
  ext R
  apply and_congr_right
  intro hR
  apply and_congr_right
  intro ht
  exact pair20_triple_finite_iff s hs R hR ht

/-- All three marked pairs have exactly the full-triple affine dimension. -/
theorem marked_pair_finrank (s : State) (hs : IsUnitSource s)
    (J : Finset (Fin 3))
    (hJ : J = {0, 1} ∨ J = {1, 2} ∨ J = {2, 0}) :
    finrank ℝ (affineSpan ℝ (selectedCompatibleStates J s)).direction =
      finrank ℂ (complexKernel (W3 s)) ^ 2 - 1 := by
  rcases hJ with rfl | rfl | rfl
  · rw [pair01_eq_compatible s hs, compatible_finrank s hs]
  · rw [pair12_eq_compatible s hs, compatible_finrank s hs]
  · rw [pair20_eq_compatible s hs, compatible_finrank s hs]

private theorem marked_pair_cases (i j : Fin 3) (hij : i ≠ j) :
    ({i, j} : Finset (Fin 3)) = {0, 1} ∨
      ({i, j} : Finset (Fin 3)) = {1, 2} ∨
      ({i, j} : Finset (Fin 3)) = {2, 0} := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide

/-- Any two distinct labels among the three marked blocks give the full set. -/
theorem two_block_eq_compatible (s : State) (hs : IsUnitSource s)
    (i j : Fin 3) (hij : i ≠ j) :
    selectedCompatibleStates {i, j} s = compatibleStates s := by
  rcases marked_pair_cases i j hij with h | h | h
  · rw [h, pair01_eq_compatible s hs]
  · rw [h, pair12_eq_compatible s hs]
  · rw [h, pair20_eq_compatible s hs]

/-- The dimension formula for any two distinct marked blocks. -/
theorem two_block_finrank (s : State) (hs : IsUnitSource s)
    (i j : Fin 3) (hij : i ≠ j) :
    finrank ℝ (affineSpan ℝ (selectedCompatibleStates {i, j} s)).direction =
      finrank ℂ (complexKernel (W3 s)) ^ 2 - 1 := by
  rw [two_block_eq_compatible s hs i j hij, compatible_finrank s hs]

/-- The face and dimension assertions for any distinct pair, as in Corollary 6.3. -/
theorem two_block_face_and_finrank (s : State) (hs : IsUnitSource s)
    (i j : Fin 3) (hij : i ≠ j) :
    IsExposed ℝ allDensity (selectedCompatibleStates {i, j} s) ∧
      Convex ℝ (selectedCompatibleStates {i, j} s) ∧
      IsExtreme ℝ allDensity (selectedCompatibleStates {i, j} s) ∧
      finrank ℝ (affineSpan ℝ (selectedCompatibleStates {i, j} s)).direction =
        finrank ℂ (complexKernel (W3 s)) ^ 2 - 1 := by
  rw [two_block_eq_compatible s hs i j hij]
  exact compatible_face_and_finrank s hs

end
end SedenionicHopf.DensityFaceDimensions
