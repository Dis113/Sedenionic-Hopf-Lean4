import SedenionicHopf.MatrixSpectra

/-! Relates the exact characteristic determinants of the *full* marked
witnesses on the aligned critical slice to their least strictly positive
characteristic roots. A characteristic root is an eigenvalue in finite
dimension; multiplicities are retained by the determinant, even at the rank
jump. No claim about the full orientation-reduction proof is made here. -/
namespace SedenionicHopf
namespace CriticalGap
noncomputable section
open Matrix MatrixWitness MatrixSpectra SpectralBlocks
open scoped Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The critical Fourier norm constraint follows from the actual unit source. -/
theorem critical_norm (s : State) (hs : IsUnitSource s) (ha : A s = 0) :
    Vec7.sq (z s)+(d s)^2+(xi s)^2=1 := by
  have hz : Vec7.sq (z s) = 4*Vec7.sq (Vec7.cross s.u s.v) := by
    simp [z,Vec7.sq,Vec7.scale] <;> ring
  have hn : Vec7.sq s.u + Vec7.sq s.v = 1 := by
    simpa [IsUnitSource,sourceSq,ha] using hs
  rw [hz,Vec7.cross_norm,d,xi]
  calc
    _ = (Vec7.sq s.u + Vec7.sq s.v)^2 := by ring
    _ = 1 := by rw [hn] <;> norm_num

theorem aligned_norm (s : State) (hs : IsUnitSource s) (ha : A s = 0) (k : ℝ)
    (hz : z s = axis k) : k^2+(d s)^2+(xi s)^2=1 := by
  have h := critical_norm s hs ha
  rw [hz] at h
  simpa [axis,Vec7.sq] using h

/-- Spectral gap defined by the least strictly positive root of the actual
characteristic determinant. This does not discard the multiplicity at zero. -/
def LeastPositiveRoot (M : Mat16) (g : ℝ) : Prop :=
  0 < g ∧ cdet M g = 0 ∧ ∀ x : ℝ, 0 < x → cdet M x = 0 → g ≤ x

theorem W2_as_half (s : State) : W2 s = (2 : ℝ) • (1-halfPair s) := by
  ext i j
  simp [W2,halfPair,Matrix.smul_apply] <;> ring

theorem W3_as_third (s : State) : W3 s = (3 : ℝ) • (1-thirdTriple s) := by
  ext i j
  simp [W3,W2,thirdTriple,Matrix.smul_apply] <;> ring

theorem W2_cdet (s : State) (x : ℝ) :
    cdet (W2 s) x = 2^16 * cdet (halfPair s) (1-x/2) := by
  have h : x • (1 : Mat16) - W2 s =
      (-2 : ℝ) • ((1-x/2) • (1 : Mat16) - halfPair s) := by
    rw [W2_as_half]
    ext i j
    simp [Matrix.smul_apply] <;> ring
  have hs : (-2 : ℝ) ^ Fintype.card (Fin 16) = (2:ℝ)^16 := by
    rw [Fintype.card_fin]
    norm_num
  calc
    cdet (W2 s) x = Matrix.det (x • (1 : Mat16) - W2 s) := rfl
    _ = Matrix.det ((-2 : ℝ) • ((1-x/2) • (1 : Mat16) - halfPair s)) :=
      congrArg Matrix.det h
    _ = (-2 : ℝ)^Fintype.card (Fin 16) * cdet (halfPair s) (1-x/2) :=
      Matrix.det_smul _ _
    _ = (2:ℝ)^16 * cdet (halfPair s) (1-x/2) :=
      congrArg (fun y : ℝ => y * cdet (halfPair s) (1-x/2)) hs

theorem W3_cdet (s : State) (x : ℝ) :
    cdet (W3 s) x = 3^16 * cdet (thirdTriple s) (1-x/3) := by
  have h : x • (1 : Mat16) - W3 s =
      (-3 : ℝ) • ((1-x/3) • (1 : Mat16) - thirdTriple s) := by
    rw [W3_as_third]
    ext i j
    simp [Matrix.smul_apply] <;> ring
  have hs : (-3 : ℝ) ^ Fintype.card (Fin 16) = (3:ℝ)^16 := by
    rw [Fintype.card_fin]
    norm_num
  calc
    cdet (W3 s) x = Matrix.det (x • (1 : Mat16) - W3 s) := rfl
    _ = Matrix.det ((-3 : ℝ) • ((1-x/3) • (1 : Mat16) - thirdTriple s)) :=
      congrArg Matrix.det h
    _ = (-3 : ℝ)^Fintype.card (Fin 16) * cdet (thirdTriple s) (1-x/3) :=
      Matrix.det_smul _ _
    _ = (3:ℝ)^16 * cdet (thirdTriple s) (1-x/3) :=
      congrArg (fun y : ℝ => y * cdet (thirdTriple s) (1-x/3)) hs

theorem pairQuartic_factor (d0 xi0 r x : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r^2=d0^2+xi0^2) :
    pairQuartic d0 xi0 x = (x-aplus r)*(x+aplus r)*(x-aminus r)*(x+aminus r) := by
  have hs : 0 ≤ 4-3*r^2 := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have he := Real.sq_sqrt hs
  unfold pairQuartic aplus aminus
  -- First use the exact square-root relation, then the radial invariant.
  calc
    _ = x^4-(3*r^2+2)*x^2/4+(3*r^2-1)^2/16 := by rw [h]; ring
    _ = _ := by
      linear_combination ((21*r^2-(Real.sqrt (4-3*r^2))^2+32*x^2-4)/256) * he

theorem pair_full_factors (s : State) (hs : IsUnitSource s) (ha : A s = 0) (k r x : ℝ)
    (hz : z s = axis k) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hr2 : r^2=(d s)^2+(xi s)^2) :
    cdet (W2 s) x = x^6*(x-4)^6*
      (x-2*(1-aplus r))*(x-2*(1+aplus r))*
      (x-2*(1-aminus r))*(x-2*(1+aminus r)) := by
  rw [W2_cdet,actual_pair_axis_det s k _ ha hz (aligned_norm s hs ha k hz),
    pairQuartic_factor _ _ r _ hr hr1 hr2]
  ring

theorem triple_full_factors (s : State) (hs : IsUnitSource s) (ha : A s = 0) (k r x : ℝ)
    (hz : z s = axis k) (hr2 : r^2=(d s)^2+(xi s)^2) :
    cdet (W3 s) x = x^6*(x-6)^6*(x-3)^2*(x-3*(1-r))*(x-3*(1+r)) := by
  rw [W3_cdet,actual_triple_axis_det s k _ ha hz (aligned_norm s hs ha k hz)]
  have h : (1-x/3)^2-(d s)^2-(xi s)^2 = (1-x/3)^2-r^2 := by rw [hr2]; ring
  rw [h]
  ring

theorem pair_min_root (s : State) (hs : IsUnitSource s) (ha : A s = 0) (k r : ℝ)
    (hz : z s = axis k) (hr : 0 ≤ r) (hr1 : r < 1) (hr2 : r^2=(d s)^2+(xi s)^2) :
    LeastPositiveRoot (W2 s) (criticalPairGap r) := by
  have hden : 0 < 4-3*r+Real.sqrt (4-3*r^2) := by linarith [Real.sqrt_nonneg (4-3*r^2)]
  have hg : 0 < criticalPairGap r := by
    rw [pair_gap_factor r hr hr1.le]
    have hp : 0 < 1-r^2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]
    unfold pairCoeff
    have hplus : 0 < 1+r := by linarith
    exact mul_pos (pow_pos hp _) (div_pos (by norm_num) (mul_pos (pow_pos hplus _) hden))
  have hgp : criticalPairGap r = 2*(1-aplus r) := by unfold criticalPairGap aplus; ring
  have h0 : 0 ≤ aplus r := by unfold aplus; linarith [Real.sqrt_nonneg (4-3*r^2)]
  have h1 : aminus r ≤ aplus r := by unfold aminus aplus; linarith [Real.sqrt_nonneg (4-3*r^2)]
  have h2 : -aminus r ≤ aplus r := by unfold aminus aplus; linarith
  refine ⟨hg,?_,?_⟩
  · rw [pair_full_factors s hs ha k r _ hz hr hr1.le hr2,hgp] <;> ring
  · intro x hx hroot
    rw [pair_full_factors s hs ha k r x hz hr hr1.le hr2] at hroot
    by_contra! hlt
    have h4 : x < 4 := by linarith
    have hminus : x < 2*(1-aplus r) := by linarith
    have hplus : x < 2*(1+aplus r) := by linarith
    have hminus' : x < 2*(1-aminus r) := by linarith
    have hplus' : x < 2*(1+aminus r) := by linarith
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (ne_of_gt hx)) (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt h4))))
      (sub_ne_zero.mpr (ne_of_lt hminus))) (sub_ne_zero.mpr (ne_of_lt hplus)))
      (sub_ne_zero.mpr (ne_of_lt hminus'))) (sub_ne_zero.mpr (ne_of_lt hplus'))) hroot

theorem triple_min_root (s : State) (hs : IsUnitSource s) (ha : A s = 0) (k r : ℝ)
    (hz : z s = axis k) (hr : 0 ≤ r) (hr1 : r < 1) (hr2 : r^2=(d s)^2+(xi s)^2) :
    LeastPositiveRoot (W3 s) (criticalTripleGap r) := by
  have hg : 0 < criticalTripleGap r := by unfold criticalTripleGap; linarith
  refine ⟨hg,?_,?_⟩
  · rw [triple_full_factors s hs ha k r _ hz hr2]
    unfold criticalTripleGap; ring
  · intro x hx hroot
    rw [triple_full_factors s hs ha k r x hz hr2] at hroot
    by_contra! hlt
    unfold criticalTripleGap at hlt
    have h6 : x < 6 := by linarith
    have h3 : x < 3 := by linarith
    have hp : x < 3*(1+r) := by linarith
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (ne_of_gt hx)) (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt h6))))
      (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt h3)))) (sub_ne_zero.mpr (ne_of_lt hlt)))
      (sub_ne_zero.mpr (ne_of_lt hp))) hroot

/-- The gap functions in Gaps.lean now describe the characteristic gaps of
    the actual witnesses on every noncollinear source in the aligned slice.
    Together with pair_gap_limit and triple_gap_limit this connects the
    scalar asymptotics to the matrix problem, not only to a chosen formula. -/
theorem axis_least_positive_roots (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (k : ℝ) (hz : z s = axis k) (hk : k ≠ 0) :
    LeastPositiveRoot (W2 s) (axisPairGap k) ∧
      LeastPositiveRoot (W3 s) (axisTripleGap k) := by
  have hn := aligned_norm s hs ha k hz
  have hrad : 0 ≤ 1-k^2 := by nlinarith [sq_nonneg (d s),sq_nonneg (xi s)]
  let r := Real.sqrt (1-k^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (d s)^2+(xi s)^2 := by
    dsimp [r]
    rw [Real.sq_sqrt hrad]
    linarith
  have hk2 : 0 < k^2 := by positivity
  have hr1 : r < 1 := by
    by_contra! hh
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh)]
  exact ⟨pair_min_root s hs ha k r hz hr0 hr1 hr2,
    triple_min_root s hs ha k r hz hr0 hr1 hr2⟩

/-- Collinear rank-jump endpoint: the closing root joins the kernel. -/
theorem collinear_pair_factors (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hz : z s = axis 0) (x : ℝ) :
    cdet (W2 s) x = x^7*(x-4)^7*(x-1)*(x-3) := by
  have hn := aligned_norm s hs ha 0 hz
  have hr : (1:ℝ)^2=(d s)^2+(xi s)^2 := by nlinarith only [hn]
  rw [pair_full_factors s hs ha 0 1 x hz (by norm_num) (by norm_num) hr]
  have hp : aplus 1 = 1 := by norm_num [aplus]
  have hm : aminus 1 = 1/2 := by norm_num [aminus]
  rw [hp,hm]
  ring

theorem collinear_triple_factors (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hz : z s = axis 0) (x : ℝ) :
    cdet (W3 s) x = x^7*(x-6)^7*(x-3)^2 := by
  have hn := aligned_norm s hs ha 0 hz
  have hr : (1:ℝ)^2=(d s)^2+(xi s)^2 := by nlinarith only [hn]
  rw [triple_full_factors s hs ha 0 1 x hz hr]
  ring

theorem collinear_pair_gap (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hz : z s = axis 0) : LeastPositiveRoot (W2 s) 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [collinear_pair_factors s hs ha hz] <;> norm_num
  · intro x hx hroot
    rw [collinear_pair_factors s hs ha hz] at hroot
    by_contra! hlt
    have h4 : x < 4 := by linarith
    have h3 : x < 3 := by linarith
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ne_of_gt hx))
      (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt h4)))) (sub_ne_zero.mpr (ne_of_lt hlt)))
      (sub_ne_zero.mpr (ne_of_lt h3))) hroot

theorem collinear_triple_gap (s : State) (hs : IsUnitSource s) (ha : A s = 0)
    (hz : z s = axis 0) : LeastPositiveRoot (W3 s) 3 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [collinear_triple_factors s hs ha hz] <;> norm_num
  · intro x hx hroot
    rw [collinear_triple_factors s hs ha hz] at hroot
    by_contra! hlt
    have h6 : x < 6 := by linarith
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ne_of_gt hx))
      (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt h6))))
      (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_lt hlt)))) hroot

end
end CriticalGap
end SedenionicHopf
