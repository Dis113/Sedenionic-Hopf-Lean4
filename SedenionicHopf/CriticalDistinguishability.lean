import SedenionicHopf.FiniteMeasurements
import SedenionicHopf.WitnessKernels

/-!
# A pure state and a uniform mixture with the same 27 marked readings

On the noncollinear critical locus, the full witness kernel has complex
dimension six. Choose an orthonormal basis there. Its first ray and the
uniform mixture of all six rays match all the marked observations. A further
measurement projecting onto the first ray has expectations one and one sixth.
-/

namespace SedenionicHopf.CriticalDistinguishability

open Matrix MatrixWitness QuantumSupport FiniteMeasurements WitnessKernels Module
open scoped Matrix BigOperators ComplexOrder
noncomputable section

abbrev Frame := Matrix (Fin 16) (Fin 6) ℂ
abbrev LocalMatrix := Matrix (Fin 6) (Fin 6) ℂ

/-- Projection onto the first ray in orthonormal coordinates on the kernel. -/
def firstRay : LocalMatrix := diagonal (fun i => if i = 0 then 1 else 0)

/-- The uniform density on the six-dimensional kernel. -/
def uniformSix : LocalMatrix := diagonal (fun _ => (1 / 6 : ℂ))

/-- Embed a six-dimensional matrix using the columns of the given frame. -/
def liftState (J : Frame) (R : LocalMatrix) : CMat := J * R * Jᴴ

/-- The 27 scalar target readings for the three marked blocks. -/
def agrees (s : State) (R : CMat) : Prop :=
  ∀ j : Fin 3, ∀ i : Fin 9, expect R (obs j (basisDir i)) = toDir (target j s) i

private theorem trace_lift (J : Frame) (hJ : Jᴴ * J = 1) (R : LocalMatrix) :
    (liftState J R).trace = R.trace := by
  rw [liftState, trace_mul_cycle, hJ, one_mul]

private theorem mul_lift (J : Frame) (hJ : Jᴴ * J = 1) (R T : LocalMatrix) :
    liftState J R * liftState J T = liftState J (R * T) := by
  unfold liftState
  calc
    _ = (J * R) * (Jᴴ * J) * T * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc J R T]

private theorem rank_lift (J : Frame) (hJ : Jᴴ * J = 1) (R : LocalMatrix) :
    (liftState J R).rank = R.rank := by
  have recover : Jᴴ * liftState J R * J = R := by
    calc
      _ = (Jᴴ * J) * R * (Jᴴ * J) := by simp only [liftState, Matrix.mul_assoc]
      _ = R := by rw [hJ, Matrix.one_mul, Matrix.mul_one]
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  calc
    R.rank = (Jᴴ * liftState J R * J).rank := congrArg Matrix.rank recover.symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem agrees_lift (s : State) (hs : IsUnitSource s) (J : Frame)
    (hJ : Jᴴ * J = 1) (hK : complexify (W3 s) * J = 0)
    (R : LocalMatrix) (hR : R.PosSemidef) (ht : R.trace = 1) :
    agrees s (liftState J R) := by
  have hpsd : (liftState J R).PosSemidef := hR.mul_mul_conjTranspose_same J
  have hface := (finite_exact_support Finset.univ s hs (liftState J R) hpsd
    ((trace_lift J hJ R).trans ht)).2
  have hsup : selectedWitness Finset.univ s * liftState J R = 0 := by
    rw [selectedWitness_all, liftState, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hK,
      Matrix.zero_mul, Matrix.zero_mul]
  simpa [agrees] using hface hsup

/-- The two candidate densities are explicit once the orthonormal frame is
chosen. They agree on every marked observable and the first-ray projection
separates them with exact Born probabilities. -/
theorem distinguish_in_frame (s : State) (hs : IsUnitSource s) (J : Frame)
    (hJ : Jᴴ * J = 1) (hK : complexify (W3 s) * J = 0) :
    let P := liftState J firstRay
    let M := liftState J uniformSix
    P.PosSemidef ∧ P.trace = 1 ∧ M.PosSemidef ∧ M.trace = 1 ∧
    P.rank = 1 ∧ M.rank = 6 ∧ agrees s P ∧ agrees s M ∧
    P * P = P ∧ expect P P = 1 ∧ expect M P = 1 / 6 := by
  classical
  dsimp only
  have hp : firstRay.PosSemidef := posSemidef_diagonal_iff.mpr (by
    intro i; split <;> simp)
  have hpt : firstRay.trace = 1 := by simp [firstRay, trace_diagonal]
  have hm : uniformSix.PosSemidef := posSemidef_diagonal_iff.mpr (by
    intro i
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 6)))
  have hmt : uniformSix.trace = 1 := by norm_num [uniformSix, trace_diagonal]
  have hpr : firstRay.rank = 1 := by simp [firstRay, rank_diagonal]
  have hmr : uniformSix.rank = 6 := by norm_num [uniformSix, rank_diagonal]
  have hpp : firstRay * firstRay = firstRay := by
    rw [firstRay, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  have hmp : (uniformSix * firstRay).trace = 1 / 6 := by
    simp [uniformSix, firstRay, diagonal_mul_diagonal, trace_diagonal, mul_ite]
  refine ⟨hp.mul_mul_conjTranspose_same J, (trace_lift J hJ _).trans hpt,
    hm.mul_mul_conjTranspose_same J, (trace_lift J hJ _).trans hmt,
    (rank_lift J hJ _).trans hpr, (rank_lift J hJ _).trans hmr,
    agrees_lift s hs J hJ hK _ hp hpt, agrees_lift s hs J hJ hK _ hm hmt,
    ?_, ?_, ?_⟩
  · rw [mul_lift J hJ, hpp]
  · rw [expect, mul_lift J hJ, trace_lift J hJ, hpp, hpt]
    rfl
  · rw [expect, mul_lift J hJ, trace_lift J hJ, hmp]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_re (1 / 6 : ℝ))

/-- An orthonormal complex six-frame supported in the actual witness kernel
exists at every noncollinear critical unit source. -/
theorem exists_kernel_frame (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hw : Vec7.cross s.u s.v ≠ Vec7.zero) :
    ∃ J : Frame, Jᴴ * J = 1 ∧ complexify (W3 s) * J = 0 := by
  classical
  let e : C16 ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 16) := (WithLp.linearEquiv 2 ℂ C16).symm
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 16)) := (complexKernel (W3 s)).map e.toLinearMap
  have hdim : finrank ℂ K = 6 :=
    (e.finrank_map_eq _).trans (triple_complex_dim_noncollinear s hs ha hw)
  let b := (stdOrthonormalBasis ℂ K).reindex (finCongr hdim)
  let J : Frame := fun i j => (b j).val i
  refine ⟨J, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    change @inner ℂ (EuclideanSpace ℂ (Fin 16)) _ (b i).val (b j).val = _ at h
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, J,
      PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def] using h
  · apply Matrix.ext
    intro i j
    obtain ⟨x, hx, hxe⟩ := (b j).property
    have hk := (mem_complexKernel _ _).mp hx
    have heq : (fun k => J k j) = x := by
      change e.symm (b j).val = x
      rw [← hxe]
      exact e.symm_apply_apply x
    change (complexify (W3 s) *ᵥ (fun k => J k j)) i = 0
    rw [heq]
    exact congrFun hk i

/-- For every such source, there exist normalized positive densities with the
same 27 readings. The first density is itself a projective measurement
which returns one on the pure state and one sixth on the mixture. -/
theorem critical_distinguishable_states (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hw : Vec7.cross s.u s.v ≠ Vec7.zero) :
    ∃ P M : CMat, P.PosSemidef ∧ P.trace = 1 ∧ M.PosSemidef ∧ M.trace = 1 ∧
      P.rank = 1 ∧ M.rank = 6 ∧ agrees s P ∧ agrees s M ∧
      P * P = P ∧ expect P P = 1 ∧ expect M P = 1 / 6 ∧ P ≠ M := by
  obtain ⟨J, hJ, hK⟩ := exists_kernel_frame s hs ha hw
  obtain ⟨hp, hpt, hm, hmt, hpr, hmr, hap, ham, hpp, h1, h6⟩ := distinguish_in_frame s hs J hJ hK
  refine ⟨_, _, hp, hpt, hm, hmt, hpr, hmr, hap, ham, hpp, h1, h6, ?_⟩
  intro heq
  rw [← heq, h1] at h6
  norm_num at h6

/-- A rational unit source with noncollinear imaginary coordinates. -/
def exampleSource : State :=
  ⟨0, 0, ⟨3 / 5, 0, 0, 0, 0, 0, 0⟩, ⟨0, 4 / 5, 0, 0, 0, 0, 0⟩⟩

/-- At this source, distinct rank-one and rank-six densities agree on all 27
marked readings and are separated by the additional projector. -/
theorem explicit_distinguishable_states :
    ∃ P M : CMat, P.PosSemidef ∧ P.trace = 1 ∧ M.PosSemidef ∧ M.trace = 1 ∧
      P.rank = 1 ∧ M.rank = 6 ∧ agrees exampleSource P ∧ agrees exampleSource M ∧
      P * P = P ∧ expect P P = 1 ∧ expect M P = 1 / 6 ∧ P ≠ M := by
  apply critical_distinguishable_states exampleSource
  · norm_num [IsUnitSource, sourceSq, A, Vec7.sq, exampleSource]
  · norm_num [A, exampleSource]
  · intro h
    have h3 := congrArg Vec7.x3 h
    norm_num [exampleSource, Vec7.cross, Vec7.zero] at h3

end
end SedenionicHopf.CriticalDistinguishability
