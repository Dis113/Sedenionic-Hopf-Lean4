import SedenionicHopf.CauchyPolydisk

/-!
# Holomorphicity of the actual iterated Cauchy projection

The proof uses the literal recursion in `CauchyPolydisk.projection`. Its
induction simultaneously establishes holomorphicity in the processed
coordinates and continuity of the actual complex Fréchet derivative in
all further topological parameters. The original boundary data need only
be continuous; no separate holomorphicity or output derivative is assumed.
-/

namespace SedenionicHopf.CauchyPolydiskAnalytic

open Set Metric CauchyPolydisk
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coordinate polydisk is open in the actual finite product topology. -/
theorem isOpen_polydisk (n : ℕ) (R : ℝ) : IsOpen (polydisk n R) := by
  have heq : polydisk n R = ⋂ j : Fin n, {z : Space n | ‖z j‖ < R} := by
    ext z
    simp [polydisk]
  rw [heq]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt (continuous_apply j).norm continuous_const)

private def splitCoordinates (n : ℕ) : Space (n + 1) →L[ℂ] (Space n × ℂ) :=
  (ContinuousLinearMap.pi (fun j : Fin n => ContinuousLinearMap.proj j.succ)).prod
    (ContinuousLinearMap.proj (0 : Fin (n + 1)))

private theorem splitCoordinates_apply (n : ℕ) (z : Space (n + 1)) :
    splitCoordinates n z = (Fin.tail z, z 0) := rfl

private theorem splitCoordinates_mem {n : ℕ} {R : ℝ} {z : Space (n + 1)}
    (hz : z ∈ polydisk (n + 1) R) :
    splitCoordinates n z ∈ polydisk n R ×ˢ ball (0 : ℂ) R := by
  exact ⟨tail_mem_polydisk hz, by simpa only [mem_ball, dist_zero_right] using hz 0⟩

set_option maxHeartbeats 600000 in
/-- The actual iterated projection is holomorphic in all its variables,
and its actual Fréchet derivative is continuous jointly with arbitrary
continuous external parameters. This strengthened statement is proved
directly by induction on the literal iterated integral. -/
theorem projection_regular_family (n : ℕ) {X : Type*} [TopologicalSpace X]
    {A : Set X} {R : ℝ} {F : X → Space n → E} (hR : 0 ≤ R)
    (hF : ContinuousOn (fun p : X × Space n => F p.1 p.2)
      (A ×ˢ closedPolydisk n R)) :
    (∀ a ∈ A, DifferentiableOn ℂ (projection n R (F a)) (polydisk n R)) ∧
      ContinuousOn (fun p : X × Space n => fderiv ℂ (projection n R (F p.1)) p.2)
        (A ×ˢ polydisk n R) := by
  induction n generalizing X with
  | zero =>
      constructor
      · intro a ha z hz
        exact (hasFDerivAt_of_subsingleton (𝕜 := ℂ) (projection 0 R (F a)) z).differentiableAt.differentiableWithinAt
      · apply continuousOn_const.congr
        intro p hp
        exact (hasFDerivAt_of_subsingleton (𝕜 := ℂ) (projection 0 R (F p.1)) p.2).fderiv
  | succ n ih =>
      let G : (X × ℂ) → Space n → E := fun a w => F a.1 (Fin.cons a.2 w)
      have hcons : Continuous (fun p : (X × ℂ) × Space n =>
          (Fin.cons p.1.2 p.2 : Space (n + 1))) := by
        apply continuous_pi
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using (continuous_snd.comp continuous_fst :
            Continuous (fun p : (X × ℂ) × Space n => p.1.2))
        · simpa using ((continuous_apply j).comp continuous_snd :
            Continuous (fun p : (X × ℂ) × Space n => p.2 j))
      have hG : ContinuousOn (fun p : (X × ℂ) × Space n => G p.1 p.2)
          ((A ×ˢ sphere (0 : ℂ) R) ×ˢ closedPolydisk n R) := by
        apply hF.comp (f := fun p : (X × ℂ) × Space n =>
          (p.1.1, Fin.cons p.1.2 p.2))
            (continuous_fst.fst.prodMk hcons).continuousOn
        intro p hp
        exact ⟨hp.1.1, mem_closedPolydisk_cons.mpr
          ⟨le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hp.1.2), hp.2⟩⟩
      obtain ⟨hinnerDiff, hinnerD⟩ := ih (X := X × ℂ)
        (A := A ×ˢ sphere (0 : ℂ) R) (F := G) hG
      have hinnerCont := CauchyPolydisk.continuousOn_projection_joint n hR hG
      let K : X → Space n → ℂ → E := fun a w ζ =>
        projection n R (fun y => F a (Fin.cons ζ y)) w
      have hK : ContinuousOn (fun p : X × (Space n × ℂ) => K p.1 p.2.1 p.2.2)
          (A ×ˢ (polydisk n R ×ˢ sphere (0 : ℂ) R)) := by
        apply hinnerCont.comp (f := fun p : X × (Space n × ℂ) => ((p.1, p.2.2), p.2.1))
          (by fun_prop)
        intro p hp
        exact ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
      have hKD : ContinuousOn
          (fun p : X × (Space n × ℂ) => CauchyParameter.parameterDerivative (K p.1) p.2.1 p.2.2)
          (A ×ˢ (polydisk n R ×ˢ sphere (0 : ℂ) R)) := by
        apply hinnerD.comp (f := fun p : X × (Space n × ℂ) => ((p.1, p.2.2), p.2.1))
          (by fun_prop)
        intro p hp
        exact ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
      have hKhol : ∀ a ∈ A, ∀ ζ ∈ sphere (0 : ℂ) R,
          DifferentiableOn ℂ (fun w => K a w ζ) (polydisk n R) := by
        intro a ha ζ hζ
        exact hinnerDiff (a, ζ) ⟨ha, hζ⟩
      let J : X → (Space n × ℂ) → E := fun a p =>
        CauchyProjection.projection R (K a p.1) p.2
      have hJdiff : ∀ a ∈ A, DifferentiableOn ℂ (J a)
          (polydisk n R ×ˢ ball (0 : ℂ) R) := by
        intro a ha
        apply CauchyParameter.differentiableOn_projection_joint (isOpen_polydisk n R) hR
        · exact hK.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ hp => ⟨ha, hp⟩)
        · exact hKD.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ hp => ⟨ha, hp⟩)
        · exact hKhol a ha
      have hJD : ContinuousOn (fun p : X × (Space n × ℂ) => fderiv ℂ (J p.1) p.2)
          (A ×ˢ (polydisk n R ×ˢ ball (0 : ℂ) R)) :=
        CauchyParameter.continuousOn_fderiv_projection_joint_family
          (F := K) (isOpen_polydisk n R) hR hK hKD hKhol
      have hmap : MapsTo (fun p : X × Space (n + 1) => (p.1, splitCoordinates n p.2))
          (A ×ˢ polydisk (n + 1) R) (A ×ˢ (polydisk n R ×ˢ ball (0 : ℂ) R)) :=
        fun _ hp => ⟨hp.1, splitCoordinates_mem hp.2⟩
      constructor
      · intro a ha
        change DifferentiableOn ℂ (fun z => J a (splitCoordinates n z)) (polydisk (n + 1) R)
        exact (hJdiff a ha).comp (splitCoordinates n).differentiable.differentiableOn
          (fun _ hz => splitCoordinates_mem hz)
      · have hc : ContinuousOn (fun p : X × Space (n + 1) =>
            (fderiv ℂ (J p.1) (splitCoordinates n p.2)).comp (splitCoordinates n))
            (A ×ˢ polydisk (n + 1) R) :=
          (hJD.comp (continuous_fst.prodMk
            ((splitCoordinates n).continuous.comp continuous_snd)).continuousOn hmap).clm_comp
              continuousOn_const
        apply hc.congr
        intro p hp
        have h := ((hJdiff p.1 hp.1).differentiableAt
          (((isOpen_polydisk n R).prod isOpen_ball).mem_nhds
            (splitCoordinates_mem hp.2))).hasFDerivAt.comp p.2
              (splitCoordinates n).hasFDerivAt
        exact h.fderiv

/-- The actual finite iteration is holomorphic on the open polydisk for
every input continuous on the closed polydisk. -/
theorem differentiableOn_projection (n : ℕ) {R : ℝ} {f : Space n → E}
    (hR : 0 ≤ R) (hf : ContinuousOn f (closedPolydisk n R)) :
    DifferentiableOn ℂ (projection n R f) (polydisk n R) := by
  have h := projection_regular_family n (X := Unit) (A := univ) (F := fun _ => f) hR
    (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  exact h.1 () (mem_univ ())

/-- Complex `C¹` regularity of the actual projection, with no derivative or
holomorphicity hypothesis on its original continuous boundary data. -/
theorem contDiffOn_projection (n : ℕ) {R : ℝ} {f : Space n → E}
    (hR : 0 ≤ R) (hf : ContinuousOn f (closedPolydisk n R)) :
    ContDiffOn ℂ 1 (projection n R f) (polydisk n R) := by
  have h := projection_regular_family n (X := Unit) (A := univ) (F := fun _ => f) hR
    (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hD : ContinuousOn (fderiv ℂ (projection n R f)) (polydisk n R) :=
    h.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨mem_univ (), hp⟩)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (isOpen_polydisk n R)).2
  exact ⟨h.1 () (mem_univ ()), by simp, contDiffOn_zero.mpr hD⟩

end
end SedenionicHopf.CauchyPolydiskAnalytic
