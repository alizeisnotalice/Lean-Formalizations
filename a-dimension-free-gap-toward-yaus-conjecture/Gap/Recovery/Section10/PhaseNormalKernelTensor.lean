module
public import Gap.Recovery.Section10.PhaseNormalKernelGradient
@[expose] public noncomputable section
namespace YauGap.Moving
open MeasureTheory Set Filter Geometry Heat Endpoint Recovery TensorProduct
open scoped InnerProductSpace TensorProduct

set_option maxHeartbeats 500000 in
theorem phase_normal_score_kernel_borel' {n:ℕ}(hn:0<n)
    {A:Amb n→End n}(hA:Continuous A):
    ∃ W:(ℝ×Amb n)×Amb n→Amb n ⊗[ℝ] Amb n,Measurable W∧
      ∀ l>0,∀x y,W ((l,x),y)=sphereBivector n y (complement A y (gradS (kernel n l x) y)):=by
  obtain ⟨Q,hQ,hQeq⟩:=phase_normal_kernel_gradient_borel hn
  let W:=fun z:(ℝ×Amb n)×Amb n=>complement A z.2 (Q z)
  have hW:Measurable W:=
    (show Continuous (fun z:End n×Amb n=>z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      (((continuous_complement hA).measurable.comp measurable_snd).prodMk hQ)
  let B:=fun z:(ℝ×Amb n)×Amb n=>sphereBivector n z.2 (W z)
  let arg : ((ℝ×Amb n)×Amb n)→Amb n×Amb n:=fun z=>(z.2,W z)
  have hArg:Measurable arg:=measurable_snd.prodMk hW
  have hCB:Continuous (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=
    sphereBivector_continuous (n:=n) continuous_fst continuous_snd
  have hm:Measurable ((fun z:Amb n×Amb n=>sphereBivector n z.1 z.2) ∘ arg):=
    hCB.measurable.comp hArg
  have hB:Measurable B:=hm
  refine ⟨B,hB,?_⟩
  intro l hl x y
  change sphereBivector n y (complement A y (Q ((l,x),y)))=_
  rw [hQeq l hl x y]
end YauGap.Moving
