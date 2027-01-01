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

def commonM21Weight (Q:CommonPhysicalSources hn p pair s ι)(W:Amb n→ℝ)(f:ℝ→ℝ)(t:ℝ)(x:Amb n):ℝ:=
  W x*commonScaleFactor Q f t x

theorem commonM21Weight_measurable (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s)
    {W:Amb n→ℝ}(hW:Measurable W){f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f):
    Measurable (Function.uncurry (commonM21Weight Q W f)):=
  (hW.comp measurable_snd).mul (commonScaleFactor_borel Q hs hf).1

theorem commonM21Weight_dom (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s)
    {W:Amb n→ℝ}(hW:Charge W)(hWL:W=ᵐ[weighted ρ]Q.weight)
    {f:ℝ→ℝ}(hfB:∀v,f v∈Icc 0 1){c C:ℝ}
    (hSupp:∀v,f v≠0→c≤v∧v≤C)(t:ℝ):
    ∀ᵐy∂weighted ρ,0≤commonM21Weight Q W f t y∧
      commonM21Weight Q W f t y≤(centralBand c C s Q.scale t).indicator Q.weight y:=by
  filter_upwards [hWL,pair.2.2.1.2.1] with y hy hyS
  unfold commonM21Weight commonScaleFactor
  have hW₀:=hW.pos y hyS
  have h₀:=mul_nonneg hW₀ (hfB (Q.scale t y/s)).1
  refine ⟨h₀,?_⟩
  by_cases hB:y∈centralBand c C s Q.scale t
  · rw [indicator_of_mem hB,←hy]
    exact mul_le_of_le_one_right hW₀ (hfB _).2
  · have hZ:f (Q.scale t y/s)=0:=by
      by_contra hn
      have h:=hSupp _ hn
      apply hB
      change Q.scale t y∈Icc (c*s) (C*s)
      exact ⟨(le_div_iff₀ hs).mp h.1,(div_le_iff₀ hs).mp h.2⟩
    rw [hZ,mul_zero,indicator_of_notMem hB]

def commonM21AngleKernel (W:Amb n→ℝ)(g:ℝ→Amb n→ℝ)(β t:ℝ):ℝ:=
  ∫x,W x*(∫y,kernel n (β*t) x y*g t y*roundNormalTraceAngle n A x y∂weighted ρ)∂weighted ρ

set_option maxHeartbeats 1000000 in
theorem commonM21AngleKernel_measurable (pair:SmoothPair ρ A) {W:Amb n→ℝ}(hW:Measurable W)
    {g:ℝ→Amb n→ℝ}(hg:Measurable (Function.uncurry g)):
    Measurable (fun q:ℝ×ℝ=>commonM21AngleKernel (A:=A) (ρ:=ρ) W g q.1 q.2):=by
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
  let G(q:(ℝ×ℝ)×Amb n):ℝ:=W q.2*H q
  have hGm:Measurable G:=(hW.comp measurable_snd).mul hmH
  have hH:Measurable (fun q:ℝ×ℝ=>∫x,G (q,x)∂τ):=(hGm.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  unfold commonM21AngleKernel
  exact hH
end YauGap.Recovery
