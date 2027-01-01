module
public import Gap.Recovery.Section10.ActualCommonM21AnnulusBefore
public import Gap.Recovery.Section10.ActualCommonM21MixedAngleIntegrable
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}

def commonM21AnglePoint (g:ℝ→Amb n→ℝ)(β t:ℝ)(x:Amb n):ℝ:=
  ∫y,kernel n (β*t) x y*g t y*roundNormalTraceAngle n A x y∂weighted ρ

set_option maxHeartbeats 1000000 in
theorem commonM21AnglePoint_measurable (pair:SmoothPair ρ A)
    {g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g)):
    Measurable (fun q:(ℝ×ℝ)×Amb n=>commonM21AnglePoint (A:=A) (ρ:=ρ) g q.1.1 q.1.2 q.2):=by
  let τ:Measure (Amb n):=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let karg (q:((ℝ×ℝ)×Amb n)×Amb n):ℝ×(Amb n×Amb n):=(q.1.1.1*q.1.1.2,q.1.2,q.2)
  have hka:Measurable karg:=(measurable_fst.fst.fst.mul measurable_fst.fst.snd).prodMk
      (measurable_fst.snd.prodMk measurable_snd)
  let garg (q:((ℝ×ℝ)×Amb n)×Amb n):ℝ×Amb n:=(q.1.1.2,q.2)
  have hga:Measurable garg:=measurable_fst.fst.snd.prodMk measurable_snd
  let rarg(q:((ℝ×ℝ)×Amb n)×Amb n):Amb n×Amb n:=(q.1.2,q.2)
  have hra:Measurable rarg:=measurable_fst.snd.prodMk measurable_snd
  let F (q:((ℝ×ℝ)×Amb n)×Amb n):ℝ:=kernel n (q.1.1.1*q.1.1.2) q.1.2 q.2*g q.1.1.2 q.2*roundNormalTraceAngle n A q.1.2 q.2
  have hKm:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>kernel n (q.1.1.1*q.1.1.2) q.1.2 q.2):=
    (measurable_round_kernel n).comp hka
  have hgm:Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>g q.1.1.2 q.2):=hg.comp hga
  have hRC:Continuous (fun p:Amb n×Amb n=>roundNormalTraceAngle n A p.1 p.2):=roundNormalTraceAngle_continuous pair.2.1.continuous
  have hrm:Measurable ((fun p:Amb n×Amb n=>roundNormalTraceAngle n A p.1 p.2) ∘ rarg):=hRC.measurable.comp hra
  have hrm':Measurable (fun q:((ℝ×ℝ)×Amb n)×Amb n=>roundNormalTraceAngle n A q.1.2 q.2):=hrm
  have hFm:Measurable F:=(hKm.mul hgm).mul hrm'
  let H (q:(ℝ×ℝ)×Amb n):ℝ:=∫y,F (q,y)∂τ
  have hmH:Measurable H:=(hFm.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  unfold commonM21AnglePoint
  exact hmH
end YauGap.Recovery
