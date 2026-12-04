import SedenionicHopf.Completion

/-! Sharpness of the exponent in Theorem 4.3.
We use rational stereographic curves rather than the square-root curves printed
in the article. The direction (3e₁+4e₂)/5 allows exact polynomial identities.
The distances are those of Completion.lean, with no change of metric. -/
namespace SedenionicHopf
namespace Completion
namespace Sharpness
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def D1 (b : ℝ) : ℝ := 1+b^2
def D2 (b : ℝ) : ℝ := 25+13*b^2

theorem D1_pos (b : ℝ) : 0 < D1 b := by unfold D1; positivity
theorem D2_pos (b : ℝ) : 0 < D2 b := by unfold D2; positivity

def raw1 (b : ℝ) : State := ⟨rho*b,b,⟨1-b^2,0,0,0,0,0,0⟩,Vec7.zero⟩
def raw2 (b : ℝ) : State :=
  ⟨15*rho*b,15*b,⟨(3/5)*(25-13*b^2),(4/5)*(25-13*b^2),0,0,0,0,0⟩,
    ⟨0,0,-20*b,0,0,0,0⟩⟩

def stateScale (a : ℝ) (s : State) : State := ⟨a*s.a,a*s.b,Vec7.scale a s.u,Vec7.scale a s.v⟩
def blockScale (a : ℝ) (y : Block) : Block := ⟨a*y.re,Vec7.scale a y.im,a*y.height⟩

def curve1 (b : ℝ) : State := stateScale (1/D1 b) (raw1 b)
def curve2 (b : ℝ) : State := stateScale (1/D2 b) (raw2 b)

theorem sourceSq_scale (a : ℝ) (s : State) : sourceSq (stateScale a s) = a^2*sourceSq s := by
  simp only [sourceSq,A,stateScale,Vec7.sq,Vec7.scale] <;> ring

theorem raw1_norm (b : ℝ) : sourceSq (raw1 b) = (D1 b)^2 := by
  simp only [raw1,D1,sourceSq,A,Vec7.sq,Vec7.zero]
  linear_combination b^2 * rho_sq

theorem raw2_norm (b : ℝ) : sourceSq (raw2 b) = (D2 b)^2 := by
  simp only [raw2,D2,sourceSq,A,Vec7.sq]
  linear_combination (225*b^2)*rho_sq

theorem curve1_unit (b : ℝ) : IsUnitSource (curve1 b) := by
  change sourceSq (stateScale (1/D1 b) (raw1 b)) = 1
  rw [sourceSq_scale,raw1_norm]
  field_simp [ne_of_gt (D1_pos b)] <;> ring

theorem curve2_unit (b : ℝ) : IsUnitSource (curve2 b) := by
  change sourceSq (stateScale (1/D2 b) (raw2 b)) = 1
  rw [sourceSq_scale,raw2_norm]
  field_simp [ne_of_gt (D2_pos b)] <;> ring

theorem curves_regular (b : ℝ) (hb : b ≠ 0) : 0 < A (curve1 b) ∧ 0 < A (curve2 b) := by
  have h1 : (curve1 b).b ≠ 0 := mul_ne_zero (one_div_ne_zero (ne_of_gt (D1_pos b))) hb
  have h2 : (curve2 b).b ≠ 0 := mul_ne_zero (one_div_ne_zero (ne_of_gt (D2_pos b))) (mul_ne_zero (by norm_num) hb)
  constructor
  · unfold A; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · unfold A; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

theorem h0_scale (a : ℝ) (s : State) : h0 (stateScale a s) = blockScale (a^2) (h0 s) := by
  apply Block.ext
  · simp only [h0,block0,fourier,c,xi,stateScale,blockScale,Vec7.dot,Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [h0,block0,fourier,z,p,stateScale,blockScale,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  · simp only [h0,block0,fourier,t,d,stateScale,blockScale,Vec7.sq,Vec7.scale] <;> ring

theorem blockRot_scale (r a : ℝ) (s : State) :
    blockRot r (fourier (stateScale a s)) = blockScale (a^2) (blockRot r (fourier s)) := by
  apply Block.ext
  · simp only [blockRot,fourier,c,xi,d,stateScale,blockScale,Vec7.dot,Vec7.sq,Vec7.scale] <;> ring
  · apply Vec7.ext <;> simp only [blockRot,fourier,z,p,q,stateScale,blockScale,Vec7.cross,Vec7.add,Vec7.sub,Vec7.scale] <;> ring
  · simp only [blockRot,fourier,t,xi,d,stateScale,blockScale,Vec7.dot,Vec7.sq,Vec7.scale] <;> ring

theorem h1_scale (a : ℝ) (s : State) : h1 (stateScale a s) = blockScale (a^2) (h1 s) := blockRot_scale rho a s
theorem h2_scale (a : ℝ) (s : State) : h2 (stateScale a s) = blockScale (a^2) (h2 s) := blockRot_scale (-rho) a s

theorem blockScale_comp (a b : ℝ) (y : Block) : blockScale a (blockScale b y) = blockScale (a*b) y := by
  apply Block.ext
  · simp only [blockScale]; ring
  · apply Vec7.ext <;> simp only [blockScale,Vec7.scale] <;> ring
  · simp only [blockScale]; ring

theorem blockDiffSq_scale (a : ℝ) (y y' : Block) :
    blockDiffSq (blockScale a y) (blockScale a y') = a^2*blockDiffSq y y' := by
  simp only [blockDiffSq,scalars,two,blockScale,Vec7.sq,Vec7.scale,Vec7.sub] <;> ring

def den (b : ℝ) : ℝ := (D1 b)^2*(D2 b)^2

theorem den_pos (b : ℝ) : 0 < den b := mul_pos (pow_pos (D1_pos b) _) (pow_pos (D2_pos b) _)

/-- Scaling all data by the common denominator removes all divisions from
    the two polynomial checks below. -/
theorem block_raw_diff (b : ℝ) (h : State → Block)
    (hom : ∀ a s, h (stateScale a s) = blockScale (a^2) (h s)) :
    blockDiffSq (blockScale ((D2 b)^2) (h (raw1 b)))
      (blockScale ((D1 b)^2) (h (raw2 b))) =
      (den b)^2*blockDiffSq (h (curve1 b)) (h (curve2 b)) := by
  have h1 : blockScale (den b) (h (curve1 b)) = blockScale ((D2 b)^2) (h (raw1 b)) := by
    unfold curve1
    rw [hom,blockScale_comp]
    have he : den b*(1/D1 b)^2 = (D2 b)^2 := by
      unfold den; field_simp [ne_of_gt (D1_pos b)] <;> ring
    rw [he]
  have h2 : blockScale (den b) (h (curve2 b)) = blockScale ((D1 b)^2) (h (raw2 b)) := by
    unfold curve2
    rw [hom,blockScale_comp]
    have he : den b*(1/D2 b)^2 = (D1 b)^2 := by
      unfold den; field_simp [ne_of_gt (D2_pos b)] <;> ring
    rw [he]
  rw [← h1,← h2,blockDiffSq_scale]

def rawDiff (b : ℝ) (h : State → Block) : ℝ :=
  blockDiffSq (blockScale ((D2 b)^2) (h (raw1 b))) (blockScale ((D1 b)^2) (h (raw2 b)))

private theorem rho_four : rho^4 = 9 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,rho_sq]; norm_num
private theorem rho_six : rho^6 = 27 := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,rho_sq]; norm_num
private theorem rho_eight : rho^8 = 81 := by rw [show (8:ℕ) = 2*4 by decide,pow_mul,rho_sq]; norm_num

/-- Exact polynomial identity for the common-denominator pair data. -/
theorem raw_pair_polynomial (b : ℝ) :
    rawDiff b h0 + rawDiff b h1 = 384*b^4*(3*b^2+25)*den b := by
  simp only [rawDiff,blockDiffSq,scalars,two,blockScale,h0,h1,block0,blockRot,fourier,
    raw1,raw2,c,t,d,xi,p,q,z,D1,D2,den,Vec7.sq,Vec7.dot,Vec7.cross,Vec7.zero,
    Vec7.add,Vec7.sub,Vec7.scale]
  ring_nf
  simp only [rho_sq,rho_four,rho_six,rho_eight] <;> ring

/-- Exact polynomial identity for the common-denominator triple data. -/
theorem raw_triple_polynomial (b : ℝ) :
    rawDiff b h0 + rawDiff b h1 + rawDiff b h2 = 192*b^2*(45*b^4-52*b^2+75)*den b := by
  simp only [rawDiff,blockDiffSq,scalars,two,blockScale,h0,h1,h2,block0,blockRot,fourier,
    raw1,raw2,c,t,d,xi,p,q,z,D1,D2,den,Vec7.sq,Vec7.dot,Vec7.cross,Vec7.zero,
    Vec7.add,Vec7.sub,Vec7.scale]
  ring_nf
  simp only [rho_sq,rho_four,rho_six,rho_eight] <;> ring

theorem pair_curve_identity (b : ℝ) :
    pairSq (curve1 b) (curve2 b)*den b = 384*b^4*(3*b^2+25) := by
  have h := raw_pair_polynomial b
  unfold rawDiff at h
  rw [block_raw_diff b h0 h0_scale,block_raw_diff b h1 h1_scale] at h
  have he : den b*(pairSq (curve1 b) (curve2 b)*den b - 384*b^4*(3*b^2+25)) = 0 := by
    unfold pairSq
    linear_combination h
  have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt (den_pos b))
  linarith

theorem triple_curve_identity (b : ℝ) :
    tripleSq (curve1 b) (curve2 b)*den b = 192*b^2*(45*b^4-52*b^2+75) := by
  have h := raw_triple_polynomial b
  unfold rawDiff at h
  rw [block_raw_diff b h0 h0_scale,block_raw_diff b h1 h1_scale,block_raw_diff b h2 h2_scale] at h
  have he : den b*(tripleSq (curve1 b) (curve2 b)*den b - 192*b^2*(45*b^4-52*b^2+75)) = 0 := by
    unfold tripleSq pairSq
    linear_combination h
  have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt (den_pos b))
  linarith

theorem pair_curve_formula (b : ℝ) : pairSq (curve1 b) (curve2 b) = 384*b^4*(3*b^2+25)/den b :=
  (eq_div_iff (ne_of_gt (den_pos b))).2 (pair_curve_identity b)

theorem triple_curve_formula (b : ℝ) : tripleSq (curve1 b) (curve2 b) = 192*b^2*(45*b^4-52*b^2+75)/den b :=
  (eq_div_iff (ne_of_gt (den_pos b))).2 (triple_curve_identity b)

/-- Coarse uniform bounds suffice to prove the sharp exponent. -/
theorem curve_bounds (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    pairDist (curve1 b) (curve2 b) ≤ 5*b^2 ∧
    b/2 ≤ tripleDist (curve1 b) (curve2 b) := by
  have hb2 : b^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ 1+b by linarith)]
  have hD1l : 1 ≤ D1 b := by unfold D1; linarith [sq_nonneg b]
  have hD2l : 25 ≤ D2 b := by unfold D2; linarith [sq_nonneg b]
  have hD1u : D1 b ≤ 2 := by unfold D1; linarith
  have hD2u : D2 b ≤ 38 := by unfold D2; linarith
  have hDl : 625 ≤ den b := by
    have hl1 : 1 ≤ (D1 b)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD1l) (show 0 ≤ D1 b+1 by linarith)]
    have hl2 : 625 ≤ (D2 b)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD2l) (show 0 ≤ D2 b+25 by linarith)]
    unfold den
    calc
      (625:ℝ) = 1*625 := by ring
      _ ≤ (D1 b)^2*(D2 b)^2 := mul_le_mul hl1 hl2 (by norm_num) (sq_nonneg _)
  have hDu : den b ≤ 5776 := by
    have hu1 : (D1 b)^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD1u) (show 0 ≤ D1 b+2 by linarith [D1_pos b])]
    have hu2 : (D2 b)^2 ≤ 1444 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD2u) (show 0 ≤ D2 b+38 by linarith [D2_pos b])]
    unfold den
    calc
      _ ≤ 4*1444 := mul_le_mul hu1 hu2 (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hpair : pairSq (curve1 b) (curve2 b) ≤ 25*b^4 := by
    rw [pair_curve_formula]
    apply (div_le_iff₀ (den_pos b)).2
    have h := mul_le_mul_of_nonneg_left (show 384*(3*b^2+25) ≤ 25*den b by linarith) (pow_nonneg hb.le 4)
    nlinarith only [h]
  have htriple : b^2/4 ≤ tripleSq (curve1 b) (curve2 b) := by
    rw [triple_curve_formula]
    apply (le_div_iff₀ (den_pos b)).2
    have h := mul_le_mul_of_nonneg_left (show den b/4 ≤ 192*(45*b^4-52*b^2+75) by linarith [pow_nonneg hb.le 4]) (sq_nonneg b)
    nlinarith only [h]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < pairDist (curve1 b) (curve2 b)+5*b^2 by linarith [Real.sqrt_nonneg (pairSq (curve1 b) (curve2 b)),sq_pos_of_ne_zero (ne_of_gt hb)])
    nlinarith only [hh,hpair,pairDist_sq (curve1 b) (curve2 b)]
  · by_contra! h
    have hdist : 0 ≤ tripleDist (curve1 b) (curve2 b) := Real.sqrt_nonneg _
    have hh := mul_pos (sub_pos.mpr h) (show 0 < b/2+tripleDist (curve1 b) (curve2 b) by linarith only [hb,hdist])
    nlinarith only [hh,htriple,tripleDist_sq (curve1 b) (curve2 b)]

/-- No exponent > 1/2 has a finite uniform constant, even along regular
    pairs of sources with a parameter arbitrarily close to zero. -/
theorem sharp_regular_pairs (gamma C delta : ℝ) (hg : 1/2 < gamma) (hC : 0 ≤ C) (hd : 0 < delta) :
    ∃ b : ℝ, 0 < b ∧ b < delta ∧
      IsUnitSource (curve1 b) ∧ IsUnitSource (curve2 b) ∧ 0 < A (curve1 b) ∧ 0 < A (curve2 b) ∧
      C * Real.rpow (pairDist (curve1 b) (curve2 b)) gamma < tripleDist (curve1 b) (curve2 b) := by
  let e := 2*gamma-1
  let M := C*Real.rpow 5 gamma
  let t0 := 1/(4*(M+1))
  have he : 0 < e := by dsimp [e]; linarith
  have hM : 0 ≤ M := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have ht0 : 0 < t0 := one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  have ht1 : t0 ≤ 1 := by
    change 1/(4*(M+1)) ≤ 1
    apply (div_le_iff₀ (by linarith : 0 < 4*(M+1))).2
    linarith
  let b0 := Real.rpow t0 (1/e)
  have hb0 : 0 < b0 := Real.rpow_pos_of_pos ht0 _
  have hb01 : b0 ≤ 1 := by
    have h := Real.rpow_le_rpow ht0.le ht1 (one_div_nonneg.mpr he.le)
    simpa [b0] using h
  let b := min (delta/2) b0
  have hb : 0 < b := lt_min (by linarith) hb0
  have hb1 : b ≤ 1 := (min_le_right _ _).trans hb01
  have hbd : b < delta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbpow : Real.rpow b e ≤ t0 := by
    have h := Real.rpow_le_rpow hb.le (min_le_right (delta/2) b0) he.le
    have hb0pow : Real.rpow b0 e = t0 := by
      change (t0 ^ (1/e : ℝ)) ^ e = t0
      rw [← Real.rpow_mul ht0.le,show (1/e)*e=1 by field_simp [ne_of_gt he],Real.rpow_one]
    exact h.trans_eq hb0pow
  have h := curve_bounds b hb hb1
  have hp : (pairDist (curve1 b) (curve2 b)) ^ gamma ≤ (5*b^2) ^ gamma :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) h.1 (by linarith : 0 ≤ gamma)
  have hpow : (5*b^2) ^ gamma = (5:ℝ) ^ gamma * (b ^ e * b) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (sq_nonneg b)]
    congr 1
    calc
      (b^2 : ℝ)^gamma = (b^(2:ℝ))^gamma := by rw [Real.rpow_two]
      _ = b^((2:ℝ)*gamma) := (Real.rpow_mul hb.le 2 gamma).symm
      _ = b^e*b := by rw [show 2*gamma=e+1 by dsimp [e]; ring,Real.rpow_add hb,Real.rpow_one]
  rw [hpow] at hp
  have hcp := mul_le_mul_of_nonneg_left hp hC
  have hm : M*t0 < 1/2 := by
    change M*(1/(4*(M+1))) < 1/2
    rw [show M*(1/(4*(M+1)))=M/(4*(M+1)) by ring]
    exact (div_lt_iff₀ (by linarith : 0 < 4*(M+1))).2 (by linarith)
  have hmp := mul_le_mul_of_nonneg_left hbpow hM
  have hmb := mul_lt_mul_of_pos_right (lt_of_le_of_lt hmp hm) hb
  have hlt : C * Real.rpow (pairDist (curve1 b) (curve2 b)) gamma < tripleDist (curve1 b) (curve2 b) := by
    change C * (pairDist (curve1 b) (curve2 b)) ^ gamma < tripleDist (curve1 b) (curve2 b)
    change C * (5:ℝ)^gamma * b^e * b < (1/2)*b at hmb
    calc
      _ ≤ C * ((5:ℝ)^gamma * (b^e * b)) := hcp
      _ = C * (5:ℝ)^gamma * b^e * b := by ring
      _ < (1/2)*b := hmb
      _ ≤ tripleDist (curve1 b) (curve2 b) := by linarith only [h.2]
  obtain ⟨hr1,hr2⟩ := curves_regular b (ne_of_gt hb)
  exact ⟨b,hb,hbd,curve1_unit b,curve2_unit b,hr1,hr2,hlt⟩

theorem no_larger_holder_pair01 (gamma : ℝ) (hg : 1/2 < gamma) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ s s' : State, IsUnitSource s → IsUnitSource s' →
      tripleDist s s' ≤ C*Real.rpow (pairDist s s') gamma := by
  rintro ⟨C,hC,h⟩
  obtain ⟨b,_,_,hu,hv,_,_,hlt⟩ := sharp_regular_pairs gamma C 1 hg hC (by norm_num)
  exact (not_lt_of_ge (h (curve1 b) (curve2 b) hu hv)) hlt

/-- The common collinear observation approached by both regular families. -/
def pole : State := raw1 0

theorem pole_critical : IsUnitSource pole ∧ A pole = 0 ∧ z pole = Vec7.zero := by
  refine ⟨?_,?_,?_⟩
  · change sourceSq (raw1 0) = 1
    rw [raw1_norm]; norm_num [D1]
  · norm_num [pole,raw1,A]
  · apply Vec7.ext <;> norm_num [pole,raw1,z,Vec7.cross,Vec7.zero,Vec7.scale]

/-- Homogeneity gives an exact polynomial test for distance to the pole. -/
theorem pole_raw_diff (D : ℝ) (hD : D ≠ 0) (s : State) (h : State → Block)
    (hom : ∀ a s, h (stateScale a s) = blockScale (a^2) (h s)) :
    blockDiffSq (h s) (blockScale (D^2) (h pole)) =
      D^4*blockDiffSq (h (stateScale (1/D) s)) (h pole) := by
  have he : blockScale (D^2) (h (stateScale (1/D) s)) = h s := by
    rw [hom,blockScale_comp,show D^2*(1/D)^2=1 by field_simp [hD] <;> ring]
    apply Block.ext
    · simp [blockScale]
    · apply Vec7.ext <;> simp [blockScale,Vec7.scale]
    · simp [blockScale]
  rw [← he,blockDiffSq_scale]
  ring

def poleRawDiff (D : ℝ) (s : State) (h : State → Block) : ℝ := blockDiffSq (h s) (blockScale (D^2) (h pole))

theorem pole1_poly (b : ℝ) :
    poleRawDiff (D1 b) (raw1 b) h0 + poleRawDiff (D1 b) (raw1 b) h1 +
      poleRawDiff (D1 b) (raw1 b) h2 = 24*b^2*(D1 b)^2 := by
  simp only [poleRawDiff,pole,blockDiffSq,scalars,two,blockScale,h0,h1,h2,block0,blockRot,fourier,
    raw1,c,t,d,xi,p,q,z,D1,Vec7.sq,Vec7.dot,Vec7.cross,Vec7.zero,Vec7.add,Vec7.sub,Vec7.scale]
  ring_nf
  simp only [rho_sq,rho_four,rho_six,rho_eight] <;> ring

theorem pole2_poly (b : ℝ) :
    poleRawDiff (D2 b) (raw2 b) h0 + poleRawDiff (D2 b) (raw2 b) h1 +
      poleRawDiff (D2 b) (raw2 b) h2 = 10200*b^2*(D2 b)^2 := by
  simp only [poleRawDiff,pole,blockDiffSq,scalars,two,blockScale,h0,h1,h2,block0,blockRot,fourier,
    raw1,raw2,c,t,d,xi,p,q,z,D2,Vec7.sq,Vec7.dot,Vec7.cross,Vec7.zero,Vec7.add,Vec7.sub,Vec7.scale]
  ring_nf
  simp only [rho_sq,rho_four,rho_six,rho_eight] <;> ring

theorem pole1_formula (b : ℝ) : tripleSq (curve1 b) pole = 24*b^2/(D1 b)^2 := by
  have h := pole1_poly b
  unfold poleRawDiff at h
  rw [pole_raw_diff _ (ne_of_gt (D1_pos b)) _ h0 h0_scale,
    pole_raw_diff _ (ne_of_gt (D1_pos b)) _ h1 h1_scale,
    pole_raw_diff _ (ne_of_gt (D1_pos b)) _ h2 h2_scale] at h
  change (D1 b)^4*blockDiffSq (h0 (curve1 b)) (h0 pole) +
    (D1 b)^4*blockDiffSq (h1 (curve1 b)) (h1 pole) +
    (D1 b)^4*blockDiffSq (h2 (curve1 b)) (h2 pole) = 24*b^2*(D1 b)^2 at h
  apply (eq_div_iff (pow_ne_zero _ (ne_of_gt (D1_pos b)))).2
  have he : (D1 b)^2*(tripleSq (curve1 b) pole*(D1 b)^2-24*b^2)=0 := by
    unfold tripleSq pairSq
    linear_combination h
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (ne_of_gt (D1_pos b)))
  linarith

theorem pole2_formula (b : ℝ) : tripleSq (curve2 b) pole = 10200*b^2/(D2 b)^2 := by
  have h := pole2_poly b
  unfold poleRawDiff at h
  rw [pole_raw_diff _ (ne_of_gt (D2_pos b)) _ h0 h0_scale,
    pole_raw_diff _ (ne_of_gt (D2_pos b)) _ h1 h1_scale,
    pole_raw_diff _ (ne_of_gt (D2_pos b)) _ h2 h2_scale] at h
  change (D2 b)^4*blockDiffSq (h0 (curve2 b)) (h0 pole) +
    (D2 b)^4*blockDiffSq (h1 (curve2 b)) (h1 pole) +
    (D2 b)^4*blockDiffSq (h2 (curve2 b)) (h2 pole) = 10200*b^2*(D2 b)^2 at h
  apply (eq_div_iff (pow_ne_zero _ (ne_of_gt (D2_pos b)))).2
  have he : (D2 b)^2*(tripleSq (curve2 b) pole*(D2 b)^2-10200*b^2)=0 := by
    unfold tripleSq pairSq
    linear_combination h
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (ne_of_gt (D2_pos b)))
  linarith

theorem pole_bounds (b : ℝ) (hb : 0 < b) :
    tripleDist (curve1 b) pole ≤ 5*b ∧ tripleDist (curve2 b) pole ≤ 5*b := by
  have h1 : 1 ≤ (D1 b)^2 := by unfold D1; nlinarith [sq_nonneg b,pow_nonneg hb.le 4]
  have h2 : 625 ≤ (D2 b)^2 := by unfold D2; nlinarith [sq_nonneg b,pow_nonneg hb.le 4]
  have hs1 : tripleSq (curve1 b) pole ≤ 25*b^2 := by
    rw [pole1_formula]
    apply (div_le_iff₀ (pow_pos (D1_pos b) _)).2
    have h := mul_le_mul_of_nonneg_left (show 24 ≤ 25*(D1 b)^2 by linarith) (sq_nonneg b)
    nlinarith only [h]
  have hs2 : tripleSq (curve2 b) pole ≤ 25*b^2 := by
    rw [pole2_formula]
    apply (div_le_iff₀ (pow_pos (D2_pos b) _)).2
    have h := mul_le_mul_of_nonneg_left (show 10200 ≤ 25*(D2 b)^2 by linarith) (sq_nonneg b)
    nlinarith only [h]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < tripleDist (curve1 b) pole+5*b by linarith [Real.sqrt_nonneg (tripleSq (curve1 b) pole)])
    nlinarith only [hh,hs1,tripleDist_sq (curve1 b) pole]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < tripleDist (curve2 b) pole+5*b by linarith [Real.sqrt_nonneg (tripleSq (curve2 b) pole)])
    nlinarith only [hh,hs2,tripleDist_sq (curve2 b) pole]

/-- The stronger local statement of Theorem 4.3: both data are arbitrarily
    close to the same collinear critical value, and no exponent > 1/2 works. -/
theorem local_sharpness (gamma C delta : ℝ) (hg : 1/2 < gamma) (hC : 0 ≤ C) (hd : 0 < delta) :
    ∃ s t : State, IsUnitSource s ∧ IsUnitSource t ∧ 0 < A s ∧ 0 < A t ∧
      tripleDist s pole < delta ∧ tripleDist t pole < delta ∧
      C*Real.rpow (pairDist s t) gamma < tripleDist s t := by
  obtain ⟨b,hb,hbd,hu,hv,ha,ha',hlt⟩ := sharp_regular_pairs gamma C (delta/5) hg hC (by linarith)
  obtain ⟨h1,h2⟩ := pole_bounds b hb
  exact ⟨curve1 b,curve2 b,hu,hv,ha,ha',by linarith,by linarith,hlt⟩

/-- Sharpness transports to both other marked pairs by the cyclic rotation. -/
theorem no_larger_holder_pair12 (gamma : ℝ) (hg : 1/2 < gamma) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ s s' : State, IsUnitSource s → IsUnitSource s' →
      tripleDist s s' ≤ C*Real.rpow (pair12Dist s s') gamma := by
  rintro ⟨C,hC,h⟩
  apply no_larger_holder_pair01 gamma hg
  refine ⟨C,hC,?_⟩
  intro s s' hs hs'
  have he := h (psi (psi s)) (psi (psi s')) (psi_unit _ (psi_unit _ hs)) (psi_unit _ (psi_unit _ hs'))
  rw [tripleDist_psi,tripleDist_psi] at he
  simpa only [pair12Dist,h1_psi,h2_psi,h0_psi,pairDist,pairSq] using he

theorem no_larger_holder_pair20 (gamma : ℝ) (hg : 1/2 < gamma) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ s s' : State, IsUnitSource s → IsUnitSource s' →
      tripleDist s s' ≤ C*Real.rpow (pair20Dist s s') gamma := by
  rintro ⟨C,hC,h⟩
  apply no_larger_holder_pair01 gamma hg
  refine ⟨C,hC,?_⟩
  intro s s' hs hs'
  have he := h (psi s) (psi s') (psi_unit _ hs) (psi_unit _ hs')
  rw [tripleDist_psi] at he
  simpa only [pair20Dist,h2_psi,h0_psi,pairDist,pairSq] using he

end
end Sharpness
end Completion
end SedenionicHopf
