module
public import Gap.Recovery.Section10.PhaseSignedAreaLaw
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}

namespace RecoveryRetainedSelection
variable (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
set_option maxHeartbeats 1500000 in
theorem sec10MarkerHeatLaw_integral {h:ℝ}(hh:0<h)
    {G:PhasePairSample (I k).dim→ℝ}(hG:Measurable G)
    (hInt:Integrable G (P.sec10MarkerHeatLaw h)):
    (∫q,G q∂P.sec10MarkerHeatLaw h)=
      ∑i∈P.indices,(P.list.weight i).toReal*(∫t,∫y,∫x,
        kernel (I k).dim (h*t) x y*P.sec10U (i,t,y)*G (i,t,y,x)
        ∂round (I k).dim∂weighted (I k).ρ∂logTime T):=by
  classical
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let ν:=sec10RowAreaLaw P.indices P.list.weight T (τ.prod (round n))
  let d(q:PhasePairSample n):ℝ≥0∞:=ENNReal.ofReal (kernel n (h*q.2.1) q.2.2.2 q.2.2.1)*
      ENNReal.ofReal (P.sec10U (q.1,q.2.1,q.2.2.1))
  have hd:Measurable d:=P.sec10MarkerHeatLaw_density_measurable h
  have hf:∀q,d q<(∞:ℝ≥0∞):=fun q=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hI:Integrable (fun q=>(d q).toReal*G q) ν:=
    (integrable_withDensity_iff_integrable_smul' hd (ae_of_all _ hf)).mp hInt
  have hF:Measurable (fun q=>(d q).toReal*G q):=hd.ennreal_toReal.mul hG
  have hW(i:ℕ):P.list.weight i=ENNReal.ofReal ((amplitudeLevel i)^2):=by
    change ENNReal.ofReal (amplitudeLevel i)^2=_; rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  change (∫q,G q∂ν.withDensity d)=_
  rw [integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ hf)]
  change (∫q,(d q).toReal*G q∂ν)=_
  rw [sec10RowAreaLaw_integral _ _ _ _ hF hI (fun i _=>by rw [hW];exact ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz:P.list.weight i=0
  · simp [hz]
  congr 1
  have hmi:Measurable (fun z:ℝ×(Amb n×Amb n)=>(i,z)):=measurable_const.prodMk measurable_id
  have hI' := integrable_finsetSum_measure.mp (show Integrable _ (∑i∈P.indices,
    P.list.weight i • Measure.map (fun z:ℝ×(Amb n×Amb n)=>(i,z)) ((logTime T).prod (τ.prod (round n)))) from hI)
  have hM := (integrable_smul_measure hz (by rw [hW]; exact ENNReal.ofReal_ne_top)).mp (hI' i hi)
  have hRow := (integrable_map_measure hF.aestronglyMeasurable hmi.aemeasurable).mp hM
  apply integral_congr_ae
  filter_upwards [hRow.prod_right_ae,logTime_ae_pos T] with t htInt ht
  have htInt':Integrable (fun z:Amb n×Amb n=>(d (i,t,z)).toReal*G (i,t,z)) (τ.prod (round n)):=htInt
  rw [integral_prod _ htInt']
  apply integral_congr_ae
  filter_upwards [(I k).pair.2.2.1.2.1] with y hy
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hK:0≤kernel n (h*t) x y:=(kernel_positive hn (mul_pos hh ht) hx hy).le
  have hu:0≤P.sec10U (i,t,y):=risingCutoff_nonneg _ _ _
  unfold d
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal hu]
end RecoveryRetainedSelection
end YauGap.Recovery
