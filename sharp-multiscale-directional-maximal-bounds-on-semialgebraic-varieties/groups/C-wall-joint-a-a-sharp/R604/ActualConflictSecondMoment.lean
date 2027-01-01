module
public import R604.ActualConflictFreshExpected

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u v

theorem FiniteMarkFamily.conflictMass_measurable {β Ω κ:Type*}[DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(H:Finset β)(c:MarkSegmentName β L B):
    Measurable (fun x:H→Ω=>μ (D.conflictSet H x c)):=by
  let S:Set ((H→Ω)×Ω):={p|p.2∈D.conflictSet H p.1 c}
  have hS:MeasurableSet S:=D.conflictSet_measurable hEx hKey hLt H c
  have hSm:∀x:H→Ω,MeasurableSet (D.conflictSet H x c):=fun x=>hS.preimage (measurable_const.prodMk measurable_id)
  have HI:Measurable (S.indicator (fun _=>(1:ℝ≥0∞))):=measurable_const.indicator hS
  have hE:∀x:H→Ω,(∫⁻y,S.indicator (fun _=>(1:ℝ≥0∞)) (x,y)∂μ)=μ (D.conflictSet H x c):=by
    intro x
    have HE:(fun y=>S.indicator (fun _=>(1:ℝ≥0∞)) (x,y))=(D.conflictSet H x c).indicator (fun _=>1):=by funext y;rfl
    rw [HE,lintegral_indicator (hSm x),lintegral_const,one_mul,Measure.restrict_apply_univ]
  have HH:Measurable (fun x=>(∫⁻y,S.indicator (fun _=>(1:ℝ≥0∞)) (x,y)∂μ)):=HI.lintegral_prod_right'
  simpa only [hE] using HH

theorem FiniteMarkFamily.momentSum_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
    (H:Finset β)(b:ℝ):
    Measurable (fun x:H→Ω=>∑c∈D.segmentFamily (L:=L) H x,(μ (D.conflictSet H x c))^b):=by
  let V:=fun x:H→Ω=>∑c∈D.segmentFamily (L:=L) H x,(μ (D.conflictSet H x c))^b
  have hR:V=(fun x:H→Ω=>∑c:MarkSegmentName β L B,if c∈D.segmentFamily H x then (μ (D.conflictSet H x c))^b else 0):=by
    funext x
    unfold V
    rw [←Finset.sum_filter]
    congr 1
    ext c
    simp
  rw [show (fun x:H→Ω=>∑c∈D.segmentFamily (L:=L) H x,(μ (D.conflictSet H x c))^b)=V by rfl,hR]
  exact Finset.measurable_sum _ (fun c _=>((D.conflictMass_measurable μ hEx hKey hLt H c).pow_const b).piecewise
    (D.segmentFamily_measurable hEx hKey hLt hEq H c) measurable_const)

/-- Actual Fubini receiver of the second random conflict moment,
with the genuine new-string counts and independent fresh objects. -/
theorem FiniteMarkFamily.secondMoment_transport {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{r B L P:ℕ}
    (D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
    (hAtom:∀j m k,μ {z|D.key z j m=k}=0)
    (hBud:∀x:β→Ω,∀y:Fin r→Ω,D.ChangeBudget (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P)
    (b:ℝ)(hb:0<b):
    let ν:=Measure.pi (fun _:β=>μ)
    let η:=Measure.pi (fun _:Fin r=>μ)
    let p:=fun (x:β→Ω) (c:MarkSegmentName β L B)=>μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c)
    let M:=fun u:ℝ=>∫⁻x:β→Ω,∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val),p x c^u∂ν
    (∫⁻z:(β→Ω)×(Fin r→Ω),∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>z.1 i.val),
      (D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b ∂ν.prod η)≤
      (conflictSegmentCountBound B (3*P) 1:ℝ≥0∞)*(M b+3*(r:ℝ≥0∞)*M (b+1)+(r:ℝ≥0∞)^2*M (b+2)):=by
  dsimp only
  let ν:=Measure.pi (fun _:β=>μ)
  let η:=Measure.pi (fun _:Fin r=>μ)
  let p:=fun (x:β→Ω) (c:MarkSegmentName β L B)=>μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c)
  let G:=fun x:β→Ω=>D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val)
  let F:=fun z:(β→Ω)×(Fin r→Ω)=>∑c∈G z.1,(D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b
  let A:ℝ≥0∞:=(conflictSegmentCountBound B (3*P) 1:ℕ)
  have hG:Measurable (fun x:β→Ω=>fun i:(Finset.univ:Finset β)=>x i):=
    Measurable.of_eval (fun i=>measurable_pi_apply i.val)
  have hGM:∀c:MarkSegmentName β L B,MeasurableSet {x|c∈G x}:=(fun c=>
    (D.segmentFamily_measurable hEx hKey hLt hEq Finset.univ c).preimage hG)
  have hp:∀c:MarkSegmentName β L B,Measurable (fun x=>p x c):=fun c=>
    (D.conflictMass_measurable μ hEx hKey hLt Finset.univ c).comp hG
  have hF:Measurable F:=by
    have H:F=(fun z:(β→Ω)×(Fin r→Ω)=>∑c:MarkSegmentName β L B,if c∈G z.1 then
        (D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b else 0):=by
      funext z
      unfold F
      rw [←Finset.sum_filter]
      congr 1
      ext c
      simp
    rw [H]
    exact Finset.measurable_sum _ (fun c _=>((((measurable_of_countable (fun k:ℕ=>(k:ℝ≥0∞))).comp (D.newSegmentCount_measurable (r:=r) hEx hKey hLt hEq c))).mul
      (((hp c).comp measurable_fst).pow_const b)).piecewise ((hGM c).preimage measurable_fst) measurable_const)
  let M:=fun u:ℝ=>fun x=>∑c∈G x,p x c^u
  have hM:∀u,Measurable (M u):=fun u=>(D.momentSum_measurable μ hEx hKey hLt hEq Finset.univ u).comp hG
  change (∫⁻z,F z∂ν.prod η)≤A*((∫⁻x,M b x∂ν)+3*(r:ℝ≥0∞)*(∫⁻x,M (b+1) x∂ν)+(r:ℝ≥0∞)^2*(∫⁻x,M (b+2) x∂ν))
  rw [lintegral_prod _ hF.aemeasurable]
  have HH:∀x,(∫⁻y,F (x,y)∂η)≤A*(M b x+3*(r:ℝ≥0∞)*M (b+1) x+(r:ℝ≥0∞)^2*M (b+2) x):=by
    intro x
    change (∫⁻y,∑c∈G x,(D.newSegmentCount x y c:ℝ≥0∞)*p x c^b∂η)≤_
    have Hm:∀c:MarkSegmentName β L B,Measurable (fun y:Fin r→Ω=>(D.newSegmentCount x y c:ℝ≥0∞)*p x c^b):=
      fun c=>((((measurable_of_countable (fun k:ℕ=>(k:ℝ≥0∞))).comp (D.newSegmentCount_measurable (r:=r) hEx hKey hLt hEq c)).comp
        (measurable_const.prodMk measurable_id))).mul measurable_const
    rw [lintegral_finsetSum _ (fun c _=>Hm c)]
    apply (Finset.sum_le_sum (fun c hc=>D.newSegmentCount_expected μ hEx hKey hLt hAtom x c hc (hBud x) b hb)).trans_eq
    change (∑c∈G x,A*(p x c^b+3*(r:ℝ≥0∞)*p x c^(b+1)+(r:ℝ≥0∞)^2*p x c^(b+2)))=_
    unfold M
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply (lintegral_mono HH).trans_eq
  have hT:Measurable (fun x=>M b x+3*(r:ℝ≥0∞)*M (b+1) x+(r:ℝ≥0∞)^2*M (b+2) x):=
    ((hM b).add (measurable_const.mul (hM (b+1)))).add (measurable_const.mul (hM (b+2)))
  have hL:Measurable (fun x=>M b x+3*(r:ℝ≥0∞)*M (b+1) x):=(hM b).add (measurable_const.mul (hM (b+1)))
  rw [lintegral_const_mul _ hT,lintegral_add_left hL,lintegral_add_left (hM b),
    lintegral_const_mul _ (hM (b+1)),lintegral_const_mul _ (hM (b+2))]

end
end R604
