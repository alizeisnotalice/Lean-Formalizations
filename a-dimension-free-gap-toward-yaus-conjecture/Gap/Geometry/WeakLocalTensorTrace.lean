module

public import Gap.Geometry.WeakLocalTensorCompatibility

/-! # The trace-free physical closure of the local corrected tensor -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def tensorVolumeTrace (n : ℕ) : Lp (TensorCoordinates n) 2 (round n) →L[ℝ] Lp ℝ 2 (round n) :=
  (innerSL ℝ (tensorCoordinates (1 : End n))).compLpL 2 (round n)

theorem tensorVolumeTrace_ae (Z : Lp (TensorCoordinates n) 2 (round n)) :
    tensorVolumeTrace n Z =ᵐ[round n] fun x => ⟪tensorCoordinates (1 : End n),Z x⟫_ℝ :=
  ContinuousLinearMap.coeFn_compLpL _ Z

theorem smooth_corrected_tensor_trace_zero_lp (hn : 0 < n) {ρ g : Amb n → ℝ}
    {A : Amb n → End n} (pair : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    tensorVolumeTrace n (smoothSymTangentToLp ⟨localHeatCorrectedTensor hn pair hg hs ht,
      localHeatCorrectedTensor_geometry hn pair hg hs ht⟩) = 0 := by
  let Z : SmoothSymTangentTensorFields n := ⟨localHeatCorrectedTensor hn pair hg hs ht,
    localHeatCorrectedTensor_geometry hn pair hg hs ht⟩
  change tensorVolumeTrace n (smoothSymTangentToLp Z) = 0
  apply Lp.ext
  filter_upwards [tensorVolumeTrace_ae (smoothSymTangentToLp Z),smoothSymTangentToLp_ae Z,
    Lp.coeFn_zero ℝ 2 (round n),round_support n] with x h₁ h₂ h₀ hx
  rw [h₁,h₂,h₀]
  change ⟪tensorCoordinates (1 : End n),tensorCoordinates (Z.val x)⟫_ℝ = 0
  have hSym (a b : Amb n) : ⟪(1 : End n) a,b⟫_ℝ = ⟪a,(1 : End n) b⟫_ℝ := rfl
  rw [real_inner_comm,tensor_inner_eq_trace _ _ hSym]
  have he : (1 : End n).comp (Z.val x) = Z.val x := by ext1 u; rfl
  rw [he]
  exact localHeatCorrectedTensor_trace_zero hn pair hg hs ht hx

theorem weakLocalCorrectedTensor_tendsto (hn : 0 < n) {ι : Type*} {l : Filter ι}
    {J₁ : ι → LocalCurrentJetLp n} {S₁ : LocalCurrentJetLp n}
    {J₂ : ι → LocalCurvatureJetLp n} {S₂ : LocalCurvatureJetLp n}
    {J₃ : ι → rankThreeRoundH1JetClosure n} {S₃ : rankThreeRoundH1JetClosure n}
    (h₁ : Tendsto J₁ l (𝓝 S₁)) (h₂ : Tendsto J₂ l (𝓝 S₂)) (h₃ : Tendsto J₃ l (𝓝 S₃)) :
    Tendsto (fun i => weakLocalCorrectedTensor hn (J₁ i) (J₂ i) (J₃ i)) l
      (𝓝 (weakLocalCorrectedTensor hn S₁ S₂ S₃)) := by
  let L := (smoothTensorLTwoSpace n).subtypeL.comp (rankThreeWeakCurlAdjointCLM hn)
  have hL := ((L.continuous.tendsto S₃).comp h₃).const_smul (1/2 : ℝ)
  have hR := ((localCurrentDerivativeLp n).continuous.tendsto S₁).comp h₁
  have hT := ((localCurvatureValueLp n).continuous.tendsto S₂).comp h₂
  exact ((localSymProjection n).continuous.tendsto _).comp ((hL.add hR).add hT)

theorem weakLocalCorrectedTensor_trace_zero_of_limit (hn : 0 < n) {ι : Type*} {l : Filter ι}
    [l.NeBot]
    {J₁ : ι → LocalCurrentJetLp n} {S₁ : LocalCurrentJetLp n}
    {J₂ : ι → LocalCurvatureJetLp n} {S₂ : LocalCurvatureJetLp n}
    {J₃ : ι → rankThreeRoundH1JetClosure n} {S₃ : rankThreeRoundH1JetClosure n}
    (h₁ : Tendsto J₁ l (𝓝 S₁)) (h₂ : Tendsto J₂ l (𝓝 S₂)) (h₃ : Tendsto J₃ l (𝓝 S₃))
    (h : ∀ᶠ i in l, tensorVolumeTrace n (weakLocalCorrectedTensor hn (J₁ i) (J₂ i) (J₃ i)) = 0) :
    tensorVolumeTrace n (weakLocalCorrectedTensor hn S₁ S₂ S₃) = 0 := by
  have hA := ((tensorVolumeTrace n).continuous.tendsto _).comp (weakLocalCorrectedTensor_tendsto hn h₁ h₂ h₃)
  have hB := tendsto_const_nhds (x := (0 : Lp ℝ 2 (round n))) (f := l)
  have he : (fun i => (0 : Lp ℝ 2 (round n))) =ᶠ[l]
      fun i => tensorVolumeTrace n (weakLocalCorrectedTensor hn (J₁ i) (J₂ i) (J₃ i)) :=
    h.mono fun _ hi => hi.symm
  exact tendsto_nhds_unique hA (hB.congr' he)

end YauGap.Geometry
