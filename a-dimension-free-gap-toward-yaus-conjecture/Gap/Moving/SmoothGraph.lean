module

public import Gap.Moving.SobolevGraph
public import YauGap.Limit.PoissonJet

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Limit InnerProductSpace

variable {n : ℕ} {τ : Measure (Amb n)} [IsFiniteMeasure τ]

theorem gradS_add {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f + g) = gradS f + gradS g := by
  funext x
  unfold gradS gradient
  change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (f + g) x)) =
    proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ f x)) +
      proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ g x))
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, map_add]

theorem gradS_smul (c : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    gradS (c • f) = c • gradS f := by
  funext x
  unfold gradS gradient
  change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (c • f) x)) =
    c • proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ f x))
  rw [fderiv_const_smul (hf.differentiable (by simp) x) c, map_smul, map_smul]

theorem hessS_add {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    hessS (f + g) = hessS f + hessS g := by
  funext x
  unfold hessS covD
  rw [gradS_add hf hg, fderiv_add ((contDiff_roundGrad hf).differentiable (by simp) x)
    ((contDiff_roundGrad hg).differentiable (by simp) x)]
  apply ContinuousLinearMap.ext
  intro z
  change proj x (fderiv ℝ (gradS f) x (proj x z) + fderiv ℝ (gradS g) x (proj x z)) =
    proj x (fderiv ℝ (gradS f) x (proj x z)) + proj x (fderiv ℝ (gradS g) x (proj x z))
  exact map_add _ _ _

theorem hessS_smul (c : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    hessS (c • f) = c • hessS f := by
  funext x
  unfold hessS covD
  rw [gradS_smul c hf, fderiv_const_smul ((contDiff_roundGrad hf).differentiable (by simp) x) c]
  apply ContinuousLinearMap.ext
  intro z
  change proj x (c • fderiv ℝ (gradS f) x (proj x z)) =
    c • proj x (fderiv ℝ (gradS f) x (proj x z))
  exact map_smul _ _ _

/-- The second-order smooth jet is a genuine linear image of smooth tests. -/
def smoothRoundJetLinear (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) :
    SmoothSphereTests n →ₗ[ℝ] RoundJetL2 τ where
  toFun f := smoothRoundJet τ hτ f.val (SmoothSphereTests.smooth f)
  map_add' f g := by
    have hf := SmoothSphereTests.smooth f
    have hg := SmoothSphereTests.smooth g
    unfold smoothRoundJet
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp only [Prod.snd_add, Prod.fst_add]
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (gradS_add hf hg)))
      · simp only [Prod.snd_add]
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (hessS_add hf hg)))
  map_smul' c f := by
    have hf := SmoothSphereTests.smooth f
    unfold smoothRoundJet
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · let hG := memLp_roundSupport hτ (contDiff_roundGrad hf).continuous
        let hG' := memLp_roundSupport hτ (contDiff_roundGrad (hf.const_smul c)).continuous
        change hG'.toLp (gradS (c • f.val)) = c • hG.toLp (gradS f.val)
        exact (hG'.toLp_congr (hG.const_smul c)
          (Filter.Eventually.of_forall (congrFun (gradS_smul c hf)))).trans
            (MemLp.toLp_const_smul c hG)
      · let hH := memLp_roundSupport hτ (contDiff_roundHess hf).continuous
        let hH' := memLp_roundSupport hτ (contDiff_roundHess (hf.const_smul c)).continuous
        change hH'.toLp (hessS (c • f.val)) = c • hH.toLp (hessS f.val)
        exact (hH'.toLp_congr (hH.const_smul c)
          (Filter.Eventually.of_forall (congrFun (hessS_smul c hf)))).trans
            (MemLp.toLp_const_smul c hH)

theorem roundH2_eq_smooth_range_closure (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) :
    roundH2 τ hτ = (smoothRoundJetLinear hτ).range.topologicalClosure := by
  unfold roundH2
  congr 1
  have he : Set.range (fun f : {f : Amb n → ℝ // ContDiff ℝ ∞ f} =>
      smoothRoundJet τ hτ f.val f.property) = (smoothRoundJetLinear hτ).range := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨⟨f.val, f.property⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨⟨f.val, SmoothSphereTests.smooth f⟩, rfl⟩
  rw [he, Submodule.span_eq]

/-- Every graph jet is a limit of actual smooth jets. -/
theorem smoothRoundH2_denseRange (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) :
    DenseRange (fun f : SmoothSphereTests n => smoothRoundH2 τ hτ f.val (SmoothSphereTests.smooth f)) := by
  intro z
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have hz : z.val ∈ (smoothRoundJetLinear hτ).range.topologicalClosure :=
    (congrArg (fun S : Submodule ℝ (RoundJetL2 τ) => z.val ∈ S)
      (roundH2_eq_smooth_range_closure hτ)) ▸ z.property
  apply closure_mono _ hz
  rintro p ⟨f, rfl⟩
  exact ⟨smoothRoundH2 τ hτ f.val (SmoothSphereTests.smooth f), ⟨f, rfl⟩, rfl⟩

end YauGap.Moving
