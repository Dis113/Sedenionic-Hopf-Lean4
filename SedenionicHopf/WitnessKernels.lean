import SedenionicHopf.FiberPlanes
import SedenionicHopf.MatrixBridge

/-!
# Witness kernels and their complex dimensions

The checked real unit-sphere fiber classification is transferred to
linear kernels of the actual matrices. Real and imaginary parts then
give an explicit real-linear equivalence for the complex kernel,
so the complex dimension is the real kernel dimension. This connects
Theorem 3.1 to the dimension assertions in Theorem 6.2.
-/
namespace SedenionicHopf
namespace WitnessKernels
open Matrix MatrixWitness MatrixBridge Witness JacobianRank FiberPlanes Module
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

abbrev R16 := Fin 16 → ℝ
abbrev C16 := Fin 16 → ℂ

theorem complex_mulVec_re (M : Mat16) (x : C16) :
    (fun i => ((complexify M) *ᵥ x) i |>.re)=M *ᵥ (fun i => (x i).re) := by
  funext i
  simp [complexify,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Complex.re_sum,Complex.mul_re]

theorem complex_mulVec_im (M : Mat16) (x : C16) :
    (fun i => ((complexify M) *ᵥ x) i |>.im)=M *ᵥ (fun i => (x i).im) := by
  funext i
  simp [complexify,Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Complex.im_sum,Complex.mul_im]

theorem real_psd_of_complexify (M : Mat16) (hM : (complexify M).PosSemidef) :
    M.PosSemidef := by
  constructor
  · change Mᴴ=M
    ext i j
    have h := congrArg (fun N : Matrix (Fin 16) (Fin 16) ℂ => (N i j).re) hM.1.eq
    simpa [complexify,Matrix.conjTranspose_apply,RingHom.mapMatrix_apply] using h
  · intro x
    have h := hM.re_dotProduct_nonneg (fun i => (x i:ℂ))
    change 0 ≤ (dotProduct (star (fun i => (x i:ℂ)))
      ((complexify M) *ᵥ (fun i => (x i:ℂ)))).re at h
    simpa [dotProduct,Complex.re_sum,Complex.mul_re,Matrix.mulVec,
      complexify,RingHom.mapMatrix_apply,star_trivial] using h

/-- Coordinate equivalence between the product model of the source and
the coordinate ordering in MatrixWitness. -/
def coordEquiv : Ambient ≃ₗ[ℝ] R16 where
  toFun x := coordinates (unpack16 x)
  invFun x := (x 0,x 1,(x 2,x 3,x 4,x 5,x 6,x 7,x 8),
    (x 9,x 10,x 11,x 12,x 13,x 14,x 15))
  left_inv x := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

def realKernel (M : Mat16) : Submodule ℝ R16 := LinearMap.ker (Matrix.toLin' M)
def complexKernel (M : Mat16) : Submodule ℂ C16 :=
  LinearMap.ker (Matrix.toLin' (complexify M))
def ambientKernel (M : Mat16) : Submodule ℝ Ambient :=
  (realKernel M).comap coordEquiv.toLinearMap

theorem mem_realKernel (M : Mat16) (x : R16) :
    x ∈ realKernel M ↔ M *ᵥ x=0 := by
  rw [realKernel,LinearMap.mem_ker,Matrix.toLin'_apply]

theorem mem_complexKernel (M : Mat16) (x : C16) :
    x ∈ complexKernel M ↔ complexify M *ᵥ x=0 := by
  rw [complexKernel,LinearMap.mem_ker,Matrix.toLin'_apply]

theorem mem_ambientKernel (M : Mat16) (x : Ambient) :
    x ∈ ambientKernel M ↔ M *ᵥ coordinates (unpack16 x)=0 := by
  change coordEquiv x ∈ realKernel M ↔ _
  exact mem_realKernel M _

def kernelCoordEquiv (M : Mat16) : ambientKernel M ≃ₗ[ℝ] realKernel M where
  toFun x := ⟨coordEquiv x.1,x.2⟩
  invFun x := ⟨coordEquiv.symm x.1,by
    change coordEquiv (coordEquiv.symm x.1) ∈ realKernel M
    simpa using x.2⟩
  left_inv x := Subtype.ext (coordEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (coordEquiv.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add coordEquiv x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul coordEquiv a x.1)

theorem kernel_dim_coordinate (M : Mat16) :
    finrank ℝ (ambientKernel M)=finrank ℝ (realKernel M) :=
  LinearEquiv.finrank_eq (kernelCoordEquiv M)

private theorem norm_nonneg (x : Ambient) : 0≤sourceSq (unpack16 x) := by
  unfold sourceSq
  exact add_nonneg (add_nonneg (A_nonneg _) (Vec7.sq_nonneg _)) (Vec7.sq_nonneg _)

private theorem norm_zero (x : Ambient) (h : sourceSq (unpack16 x)=0) : x=0 := by
  let s := unpack16 x
  change A s+Vec7.sq s.u+Vec7.sq s.v=0 at h
  have ha : A s=0 := by linarith [A_nonneg s,Vec7.sq_nonneg s.u,Vec7.sq_nonneg s.v]
  have hu : s.u=Vec7.zero := Vec7.sq_eq_zero
    (by linarith [A_nonneg s,Vec7.sq_nonneg s.u,Vec7.sq_nonneg s.v])
  have hv : s.v=Vec7.zero := Vec7.sq_eq_zero
    (by linarith [A_nonneg s,Vec7.sq_nonneg s.u,Vec7.sq_nonneg s.v])
  obtain ⟨h1,h2⟩ := scalar_zero s ha
  exact (unpack16_zero_iff x).mp (State.ext h1 h2 hu hv)

private theorem norm_scale (a : ℝ) (x : Ambient) :
    sourceSq (unpack16 (a • x))=a^2*sourceSq (unpack16 x) := by
  simp [sourceSq,A,unpack16,unpack7,Vec7.sq,smul_eq_mul] <;> ring

private theorem normalize (x : Ambient) (hx : x≠0) :
    ∃ a : ℝ, a≠0 ∧ IsUnitSource (unpack16 (a • x)) := by
  have hn : 0<sourceSq (unpack16 x) := lt_of_le_of_ne (norm_nonneg x)
    (Ne.symm (fun h => hx (norm_zero x h)))
  let r := Real.sqrt (sourceSq (unpack16 x))
  have hr : r≠0 := ne_of_gt (Real.sqrt_pos.2 hn)
  have he : r^2=sourceSq (unpack16 x) := Real.sq_sqrt hn.le
  refine ⟨1/r,one_div_ne_zero hr,?_⟩
  change sourceSq (unpack16 ((1/r) • x))=1
  rw [norm_scale,← he]
  field_simp [hr]

private theorem smul_mem_iff (V : Submodule ℝ Ambient) (a : ℝ) (ha : a≠0) (x : Ambient) :
    a • x ∈ V ↔ x ∈ V := by
  constructor
  · intro h
    have hh := V.smul_mem a⁻¹ h
    simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using hh
  · exact V.smul_mem a

/-- A real linear subspace is determined by its entire unit sphere. -/
theorem submodule_eq_of_unit (U V : Submodule ℝ Ambient)
    (h : unitIn U=unitIn V) : U=V := by
  ext x
  by_cases hx : x=0
  · subst x; simp
  · obtain ⟨a,ha,hu⟩ := normalize x hx
    have hh := Set.ext_iff.mp h (a • x)
    change (a • x ∈ U ∧ IsUnitSource (unpack16 (a • x))) ↔
      (a • x ∈ V ∧ IsUnitSource (unpack16 (a • x))) at hh
    simpa only [hu,and_true,smul_mem_iff U a ha x,smul_mem_iff V a ha x] using hh

theorem triple_unit_kernel (s : State) (hs : IsUnitSource s) :
    unitIn (ambientKernel (W3 s))=fiber s := by
  ext x
  change (x ∈ ambientKernel (W3 s) ∧ IsUnitSource (unpack16 x)) ↔
    (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x))
  have hPSD := real_psd_of_complexify _ (W3_complex_psd s hs)
  rw [mem_ambientKernel,← hPSD.dotProduct_mulVec_zero_iff (coordinates (unpack16 x))]
  change (eval (W3 s) (unpack16 x)=0 ∧ IsUnitSource (unpack16 x)) ↔ _
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx,(matrix_zero_iff s _ hs hx).mp h⟩
  · rintro ⟨hx,h⟩
    exact ⟨(matrix_zero_iff s _ hs hx).mpr h,hx⟩

theorem pair_unit_kernel (s : State) (hs : IsUnitSource s) :
    unitIn (ambientKernel (W2 s))=fiber s := by
  ext x
  change (x ∈ ambientKernel (W2 s) ∧ IsUnitSource (unpack16 x)) ↔
    (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x))
  have hPSD := real_psd_of_complexify _ (W2_complex_psd s hs)
  rw [mem_ambientKernel,← hPSD.dotProduct_mulVec_zero_iff (coordinates (unpack16 x))]
  change (eval (W2 s) (unpack16 x)=0 ∧ IsUnitSource (unpack16 x)) ↔ _
  rw [eval_W2]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx,(pair_zero_iff s _ hs hx).mp h⟩
  · rintro ⟨hx,h⟩
    exact ⟨(pair_zero_iff s _ hs hx).mpr h,hx⟩

theorem pair_triple_real_kernel (s : State) (hs : IsUnitSource s) :
    ambientKernel (W2 s)=ambientKernel (W3 s) :=
  submodule_eq_of_unit _ _ ((pair_unit_kernel s hs).trans (triple_unit_kernel s hs).symm)

private theorem unit_pair_zero_iff (a b c d : Block)
    (ha : blockSq a=1) (hb : blockSq b=1)
    (hc : blockSq c=1) (hd : blockSq d=1) :
    2-blockDot a c-blockDot b d=0 ↔ a=c ∧ b=d := by
  have hac := block_diff_identity a c
  have hbd := block_diff_identity b d
  rw [ha,hc] at hac
  rw [hb,hd] at hbd
  constructor
  · intro h
    have h1 : Completion.blockDiffSq a c=0 := by
      linarith [Completion.blockDiffSq_nonneg a c,Completion.blockDiffSq_nonneg b d]
    have h2 : Completion.blockDiffSq b d=0 := by
      linarith [Completion.blockDiffSq_nonneg a c,Completion.blockDiffSq_nonneg b d]
    exact ⟨(block_diff_zero_iff a c).mp h1,(block_diff_zero_iff b d).mp h2⟩
  · intro h
    have h1 := (block_diff_zero_iff a c).mpr h.1
    have h2 := (block_diff_zero_iff b d).mpr h.2
    linarith only [hac,hbd,h1,h2]

private theorem unit_kernel_of_eval (s : State) (M : Mat16) (hPSD : M.PosSemidef)
    (hzero : ∀ v, IsUnitSource v → (eval M v=0 ↔ SameTriple s v)) :
    unitIn (ambientKernel M)=fiber s := by
  ext x
  change (x ∈ ambientKernel M ∧ IsUnitSource (unpack16 x)) ↔
    (IsUnitSource (unpack16 x) ∧ SameTriple s (unpack16 x))
  rw [mem_ambientKernel,← hPSD.dotProduct_mulVec_zero_iff (coordinates (unpack16 x))]
  change (eval M (unpack16 x)=0 ∧ IsUnitSource (unpack16 x)) ↔ _
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx,(hzero _ hx).mp h⟩
  · rintro ⟨hx,h⟩
    exact ⟨(hzero _ hx).mpr h,hx⟩

/-- The two rotated blocks have exactly the same unit-sphere kernel as
the full three-block witness. -/
theorem pair12_unit_kernel (s : State) (hs : IsUnitSource s) :
    unitIn (ambientKernel ((1-K1 s)+(1-K2 s)))=fiber s := by
  have hp1 := involution_defect_psd _ (complexify_hermitian _ (K1_symm s))
    (complexify_square _ (K1_square s hs))
  have hp2 := involution_defect_psd _ (complexify_hermitian _ (K2_symm s))
    (complexify_square _ (K2_square s hs))
  have hPSD : (complexify ((1-K1 s)+(1-K2 s))).PosSemidef := by
    simpa only [complexify,map_add,map_sub,map_one] using hp1.add hp2
  apply unit_kernel_of_eval s _ (real_psd_of_complexify _ hPSD)
  intro v hv
  change sourceSq v=1 at hv
  have he : eval ((1-K1 s)+(1-K2 s)) v =
      2-blockDot (h1 s) (h1 v)-blockDot (h2 s) (h2 v) := by
    simp only [eval_add,eval_sub,eval_one,eval_K1,eval_K2,hv]
    ring
  rw [he]
  exact (unit_pair_zero_iff _ _ _ _ (hopf_unit s hs).2.1 (hopf_unit s hs).2.2
    (hopf_unit v hv).2.1 (hopf_unit v hv).2.2).trans (pair12_complete s v)

/-- The last and first blocks also recover the entire unit-sphere kernel. -/
theorem pair20_unit_kernel (s : State) (hs : IsUnitSource s) :
    unitIn (ambientKernel ((1-K2 s)+(1-K0 s)))=fiber s := by
  have hp2 := involution_defect_psd _ (complexify_hermitian _ (K2_symm s))
    (complexify_square _ (K2_square s hs))
  have hp0 := involution_defect_psd _ (complexify_hermitian _ (K0_symm s))
    (complexify_square _ (K0_square s hs))
  have hPSD : (complexify ((1-K2 s)+(1-K0 s))).PosSemidef := by
    simpa only [complexify,map_add,map_sub,map_one] using hp2.add hp0
  apply unit_kernel_of_eval s _ (real_psd_of_complexify _ hPSD)
  intro v hv
  change sourceSq v=1 at hv
  have he : eval ((1-K2 s)+(1-K0 s)) v =
      2-blockDot (h2 s) (h2 v)-blockDot (h0 s) (h0 v) := by
    simp only [eval_add,eval_sub,eval_one,eval_K2,eval_K0,hv]
    ring
  rw [he]
  exact (unit_pair_zero_iff _ _ _ _ (hopf_unit s hs).2.2 (hopf_unit s hs).1
    (hopf_unit v hv).2.2 (hopf_unit v hv).1).trans (pair20_complete s v)

theorem pair12_triple_real_kernel (s : State) (hs : IsUnitSource s) :
    ambientKernel ((1-K1 s)+(1-K2 s))=ambientKernel (W3 s) :=
  submodule_eq_of_unit _ _ ((pair12_unit_kernel s hs).trans (triple_unit_kernel s hs).symm)

theorem pair20_triple_real_kernel (s : State) (hs : IsUnitSource s) :
    ambientKernel ((1-K2 s)+(1-K0 s))=ambientKernel (W3 s) :=
  submodule_eq_of_unit _ _ ((pair20_unit_kernel s hs).trans (triple_unit_kernel s hs).symm)

theorem triple_real_dim_noncollinear (s : State) (hs : IsUnitSource s)
    (ha : A s=0) (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    finrank ℝ (realKernel (W3 s))=6 := by
  obtain ⟨V,hV,hf⟩ := noncollinear_unit_plane s hs ha hw
  have he : ambientKernel (W3 s)=V :=
    submodule_eq_of_unit _ _ ((triple_unit_kernel s hs).trans hf)
  rw [← kernel_dim_coordinate,he,hV]

theorem triple_real_dim_collinear (s : State) (hs : IsUnitSource s)
    (ha : A s=0) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    finrank ℝ (realKernel (W3 s))=7 := by
  obtain ⟨V,hV,hf⟩ := collinear_unit_plane s hs ha hw
  have he : ambientKernel (W3 s)=V :=
    submodule_eq_of_unit _ _ ((triple_unit_kernel s hs).trans hf)
  rw [← kernel_dim_coordinate,he,hV]

private theorem pack_neg (s : State) : pack16 (negState s)= -pack16 s := by
  repeat' apply Prod.ext
  all_goals simp [pack16,pack7,negState,Vec7.scale]

theorem triple_real_dim_regular (s : State) (hs : IsUnitSource s) (ha : 0<A s) :
    finrank ℝ (realKernel (W3 s))=1 := by
  let V := ambientKernel (W3 s)
  let L : Submodule ℝ Ambient := Submodule.span ℝ {pack16 s}
  have hmem : pack16 s ∈ V := by
    have h : pack16 s ∈ fiber s := by
      change IsUnitSource (unpack16 (pack16 s)) ∧ SameTriple s (unpack16 (pack16 s))
      rw [unpack_pack16]
      exact ⟨hs,rfl,rfl,rfl⟩
    rw [← triple_unit_kernel s hs] at h
    exact h.1
  have hLV : L≤V := (Submodule.span_singleton_le_iff_mem (pack16 s) V).mpr hmem
  have hVL : V≤L := by
    intro x hx
    by_cases h0 : x=0
    · simp [h0]
    · obtain ⟨a,ha',hu⟩ := normalize x h0
      have hm : a • x ∈ unitIn V := ⟨V.smul_mem a hx,hu⟩
      change a • x ∈ unitIn (ambientKernel (W3 s)) at hm
      rw [triple_unit_kernel s hs] at hm
      have he := (regular_fiber s (unpack16 (a • x)) ha).mp hm.2
      have hp : a • x ∈ L := by
        rcases he with he | he
        · have e := congrArg pack16 he
          rw [pack_unpack16] at e
          rw [← e]
          exact Submodule.mem_span_singleton_self _
        · have e := congrArg pack16 he
          rw [pack_neg,pack_unpack16] at e
          have e' : a • x= -pack16 s := by rw [e,neg_neg]
          rw [e']
          exact L.neg_mem (Submodule.mem_span_singleton_self _)
      exact (smul_mem_iff L a ha' x).mp hp
  have hEq : V=L := le_antisymm hVL hLV
  have hne : pack16 s≠0 := by
    intro h
    have e := congrArg unpack16 h
    rw [unpack_pack16,unpack16_zero] at e
    rw [e] at ha
    norm_num [A,DirectionalKernel.zeroState] at ha
  rw [← kernel_dim_coordinate]
  change finrank ℝ V=1
  rw [hEq]
  exact finrank_span_singleton hne

theorem complex_kernel_parts (M : Mat16) (x : C16) :
    x ∈ complexKernel M ↔
      (fun i => (x i).re) ∈ realKernel M ∧ (fun i => (x i).im) ∈ realKernel M := by
  rw [mem_complexKernel,mem_realKernel,mem_realKernel,← complex_mulVec_re,← complex_mulVec_im]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hr,hi⟩
    funext i
    apply Complex.ext
    · exact congrFun hr i
    · exact congrFun hi i

/-- The complex kernel is exactly the complexification of the real
kernel, proved via real and imaginary parts. -/
def kernelPartsEquiv (M : Mat16) :
    complexKernel M ≃ₗ[ℝ] (realKernel M × realKernel M) where
  toFun x :=
    (⟨fun i => (x.1 i).re,((complex_kernel_parts M x.1).mp x.2).1⟩,
      ⟨fun i => (x.1 i).im,((complex_kernel_parts M x.1).mp x.2).2⟩)
  invFun x := ⟨fun i => ⟨x.1.1 i,x.2.1 i⟩,
    (complex_kernel_parts M _).mpr ⟨x.1.2,x.2.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Complex.ext <;> rfl
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> rfl
  map_smul' a x := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · change (a • (x.1 i)).re = a • (x.1 i).re
      exact Complex.smul_re a (x.1 i)
    · change (a • (x.1 i)).im = a • (x.1 i).im
      exact Complex.smul_im a (x.1 i)

theorem complex_kernel_dim (M : Mat16) :
    finrank ℂ (complexKernel M)=finrank ℝ (realKernel M) := by
  have h := LinearEquiv.finrank_eq (kernelPartsEquiv M)
  rw [Module.finrank_prod] at h
  have ht := Module.finrank_mul_finrank ℝ ℂ (complexKernel M)
  have hC : finrank ℝ ℂ=2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI]
    simp
  rw [hC,h] at ht
  omega

private theorem complex_kernel_eq_of_ambient_eq (M N : Mat16)
    (h : ambientKernel M=ambientKernel N) : complexKernel M=complexKernel N := by
  have hr : realKernel M=realKernel N := by
    ext x
    have h' := SetLike.ext_iff.mp h (coordEquiv.symm x)
    change coordEquiv (coordEquiv.symm x) ∈ realKernel M ↔
      coordEquiv (coordEquiv.symm x) ∈ realKernel N at h'
    simpa using h'
  ext x
  rw [complex_kernel_parts,complex_kernel_parts,hr]

theorem pair_triple_complex_kernel (s : State) (hs : IsUnitSource s) :
    complexKernel (W2 s)=complexKernel (W3 s) :=
  complex_kernel_eq_of_ambient_eq _ _ (pair_triple_real_kernel s hs)

theorem pair12_triple_complex_kernel (s : State) (hs : IsUnitSource s) :
    complexKernel ((1-K1 s)+(1-K2 s))=complexKernel (W3 s) :=
  complex_kernel_eq_of_ambient_eq _ _ (pair12_triple_real_kernel s hs)

theorem pair20_triple_complex_kernel (s : State) (hs : IsUnitSource s) :
    complexKernel ((1-K2 s)+(1-K0 s))=complexKernel (W3 s) :=
  complex_kernel_eq_of_ambient_eq _ _ (pair20_triple_real_kernel s hs)

theorem triple_complex_dim_regular (s : State) (hs : IsUnitSource s) (ha : 0<A s) :
    finrank ℂ (complexKernel (W3 s))=1 := by
  rw [complex_kernel_dim,triple_real_dim_regular s hs ha]

theorem triple_complex_dim_noncollinear (s : State) (hs : IsUnitSource s)
    (ha : A s=0) (hw : Vec7.cross s.u s.v≠Vec7.zero) :
    finrank ℂ (complexKernel (W3 s))=6 := by
  rw [complex_kernel_dim,triple_real_dim_noncollinear s hs ha hw]

theorem triple_complex_dim_collinear (s : State) (hs : IsUnitSource s)
    (ha : A s=0) (hw : Vec7.cross s.u s.v=Vec7.zero) :
    finrank ℂ (complexKernel (W3 s))=7 := by
  rw [complex_kernel_dim,triple_real_dim_collinear s hs ha hw]

end
end WitnessKernels
end SedenionicHopf
