module

public import Gap.Angular.CommonShortProjectedPrimitive
public import Gap.Angular.CommonShortNormalBinBorel

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal YauGap.Moving

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

set_option maxHeartbeats 3000000 in
theorem common_short_projected_borel (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    {T h : ℝ} {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight)
    (ν : PhysicalSphere n → κ → Amb n) (hνm : ∀ i, Measurable (ν · i)) :
    ∃ g : (ℝ×PhysicalSphere n)×κ → Amb n ⊗[ℝ] Amb n, Measurable g ∧
      ∀ t∈Ioc 0 T,∀ x : PhysicalSphere n,∀ i : κ,
        g ((t,x),i)=commonShortProjectedPrimitive Q h t x.val (sphereBivector n x.val (ν x i)) := by
  let S:=PhysicalSphere n
  let τ:=weighted ρ
  have hWi:Integrable W τ:=(commonWeight_integrable Q hs.le).congr hWL.symm
  have hWm:Measurable (Function.uncurry (fun _ : ℝ=>W)):=hW.meas.comp measurable_snd
  obtain ⟨G,hG,hGE⟩:=variable_stress_primitive_gradient_borel hn pair (T:=T) hWm
    (fun t=>h*t) (measurable_const.mul measurable_id) (fun _ _=>hWi)
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let e (x:S) i:=sphereBivector n x.val (ν x i)
  have hem (i:κ):Measurable (fun x:S=>e x i):=by
    have hBv:Continuous (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=sphereBivector_continuous continuous_fst continuous_snd
    have harg:Measurable (fun x:S=>(x.val,ν x i)):=measurable_subtypeVal.prodMk (hνm i)
    have hBvm:Measurable (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=hBv.measurable
    change Measurable ((fun z:Amb n×Amb n=>sphereBivector n z.1 z.2) ∘ (fun x:S=>(x.val,ν x i)))
    exact hBvm.comp harg
  let g (q:(ℝ×S)×κ):=lineComplement (e q.1.2 q.2)
    (sphereBivector n q.1.2.val (G (q.1.1,q.1.2.val)))
  have hg:Measurable g:=by
    apply measurable_from_prod_countable_left
    intro i
    let H:=fun q:ℝ×S=>G (q.1,q.2.val)
    have hH:Measurable H:=hG.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
    have hBv:Continuous (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=sphereBivector_continuous continuous_fst continuous_snd
    have hBvm:Measurable (fun z:Amb n×Amb n=>sphereBivector n z.1 z.2):=hBv.measurable
    have hArg:Measurable (fun q:ℝ×S=>(q.2.val,H q)):= (measurable_subtypeVal.comp measurable_snd).prodMk hH
    have Hm:Measurable (fun q:ℝ×S=>sphereBivector n q.2.val (H q)):=by
      change Measurable ((fun z:Amb n×Amb n=>sphereBivector n z.1 z.2) ∘ (fun q:ℝ×S=>(q.2.val,H q)))
      exact hBvm.comp hArg
    have hPair:Measurable (fun q:ℝ×S=>(e q.2 i,sphereBivector n q.2.val (H q))):=((hem i).comp measurable_snd).prodMk Hm
    let E:=Amb n ⊗[ℝ] Amb n
    have hL:Continuous (fun z:E×E=>lineComplement z.1 z.2):=lineComplement_eval_continuous
    have hLm:Measurable (fun z:E×E=>lineComplement z.1 z.2):=hL.measurable
    change Measurable ((fun z:E×E=>lineComplement z.1 z.2) ∘ (fun q:ℝ×S=>(e q.2 i,sphereBivector n q.2.val (H q))))
    exact hLm.comp hPair
  refine ⟨g,hg,?_⟩
  intro t ht x i
  unfold g commonShortProjectedPrimitive
  rw [hGE t ht,stressHeatPrimitiveGradient_congr hWL]
end YauGap.Geometry
