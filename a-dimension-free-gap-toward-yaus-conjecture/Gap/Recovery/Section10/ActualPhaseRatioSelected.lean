module
public import Gap.Recovery.Section10.ActualPhaseRatioJoint

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Actual nonoscillatory quotient m₀/f, with fixed physical scalar
multiplier. The gradient is the genuine weak derivative, and support
is the same true enlarged ψ support; no projection property assumed. -/
theorem selected_nonoscillatory_ratio_joint
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ N≥0,∃ Q≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (Inormal:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      let f:=P.list.f i
      let m:=ActualPhaseP18Data.nonoscMarker (P:=P) i t
      let dm:=S.nonoscGradient i t
      let ξ:=fun y=>m y/f y
      let dξ:=S.nonoscRatioGradient i t;

      VolumeHOne ξ dξ∧(∀ᵐy∂round (I k).dim,|ξ y|≤N)∧
      (∀ᵐy∂round (I k).dim,m y=f y*ξ y)∧
      (∀ᵐy∂round (I k).dim,dm y-ξ y • gradS f y=f y • dξ y)∧
      (∀ᵐy∂round (I k).dim,P.sec10Psi i t y=0→ξ y=0∧dξ y=0)∧
      ∀{Y:Amb (I k).dim→ℝ},ContDiff ℝ ∞ Y→
        (∫ y,‖dξ y‖^2*Y y^2∂round (I k).dim)≤Q*(∫y,t⁻¹*Y y^2+‖gradS Y y‖^2∂round (I k).dim) :=by
  obtain ⟨N,hN,Q,hQ,hRat⟩:=selected_nonoscillatory_ratio L j hj c hc hK
  refine ⟨N,hN,Q,hQ,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide Inormal δ C hδ S i hi t ht f m dm ξ dξ
  obtain ⟨d,hd,hB,hVal,hGrad,hZero,hMul⟩:=hRat I r p Nmin hJ P Iwide Inormal S i hi ht
  have he:S.nonoscRatioGradient i t=ᵐ[round (I k).dim] d:=S.nonoscRatioGradient_eq_of_weak hK i t hGrad
    (hZero.mono fun _ h hz=>(h hz).2)
  refine ⟨volumeHOne_congr_ae hd EventuallyEq.rfl he.symm,hB,hVal,?_,?_,?_⟩
  · filter_upwards [hGrad,he] with y hy heq
    dsimp [dξ]
    rw [heq];exact hy
  · filter_upwards [hZero,he] with y hy heq hz
    dsimp [dξ]
    rw [heq];exact hy hz
  · intro Y hY
    have heI:(fun y=>‖dξ y‖^2*Y y^2)=ᵐ[round (I k).dim] (fun y=>‖d y‖^2*Y y^2):=he.mono fun y hy=>by
      dsimp [dξ]
      rw [hy]
    rw [integral_congr_ae heI]
    exact hMul hY

end YauGap.Recovery
