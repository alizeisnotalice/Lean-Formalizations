module
public import Gap.Recovery.Section10.ActualPhaseRatioSelected
public import Gap.Endpoint.PhaseFisherCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def nonoscSupport (i:ℕ)(t:ℝ):Set (Amb (I k).dim):={x|P.sec10Psi i t x≠0}

theorem nonoscSupport_measurable (i:ℕ)(t:ℝ):MeasurableSet (nonoscSupport (P:=P) i t):=
  ((P.sec10Psi_measurable i t) (measurableSet_singleton 0)).compl

theorem nonoscFisher_row (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
    {N:ℝ}(hN:0≤N)(hξB:∀ᵐx∂round (I k).dim,|nonoscRatio (P:=P) i t x|≤N)
    (hξzero:∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0):
    let W:=(P.Q i).weight
    let E:=nonoscSupport (P:=P) i t
    let d:=S.nonoscD₀ i t
    let dm:=S.nonoscGradient i t
    let df:=gradS (P.list.f i)
    let v:=c j*(1/4:ℝ)^4
    Integrable (currentFisher (I k).A d W) (weighted (I k).ρ)∧
    (∫x,currentFisher (I k).A d W x∂weighted (I k).ρ)≤
       (2/v)*(∫x in E,⟪(I k).A x (dm x),dm x⟫_ℝ∂weighted (I k).ρ)+
       (2*N^2/v)*(∫x in E,⟪(I k).A x (df x),df x⟫_ℝ∂weighted (I k).ρ):=by
  intro W E d dm df v
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hAC:=Measure.absolutelyContinuous_of_le_smul (p k).weighted_le
  have hv:0<v:=mul_pos (hc j) (by norm_num)
  have hWM:Measurable W:=by
    unfold W CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun z _=>((((Lp.stronglyMeasurable
      (weightedH2Value (p k) ((P.Q i).component z).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  have hFloor:∀ᵐx∂τ,x∈E→v≤W x:=Eventually.of_forall fun x hx=>(P.sec10Psi_support hj hK i hi t x hx).2
  have hξm:Measurable (nonoscRatio (P:=P) i t):=Measurable.of_uncurry_left (nonoscRatio_measurable (P:=P) i)
  have hm:=S.nonoscMarker_jet i hi ht
  have hM:MemLp dm 2 τ:=(hm.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hF:MemLp df 2 τ:=memLp_roundSupport (I k).pair.2.2.1.2.1 (contDiff_gradS (P.list.f_smooth i)).continuous
  have hmm:Measurable (nonoscMarker (P:=P) i t):=by
    unfold nonoscMarker
    exact (P.sec10Psi_measurable i t).add (((activationWeight_smooth K).continuous.measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i))).pow_const 2)
  have hDm:=volumeHOne_gradient_zero_on_value_zero hn hm hmm
  have hB:=nonoscMarker_bounds (P:=P) hK i t
  have hZ:∀ᵐx∂τ,x∉E→d x=0:=by
    filter_upwards [hAC.ae_le hDm,hAC.ae_le hξzero] with x hx hξ hz
    have he:P.sec10Psi i t x=0:=not_not.mp hz
    have hm0:nonoscMarker (P:=P) i t x=0:=le_antisymm ((hB x).2.trans_eq (by rw [he,mul_zero])) (hB x).1
    change dm x-nonoscRatio (P:=P) i t x • df x=0
    rw [show dm x=0 from hx hm0,hξ he,zero_smul,sub_zero]
  exact phase_normalized_fisher_cost (I k).pair (nonoscSupport_measurable i t) hv hWM.aestronglyMeasurable hFloor
    hξm.aestronglyMeasurable (hAC.ae_le hξB) hM hF EventuallyEq.rfl hZ

end ActualPhaseP18Data
end YauGap.Recovery
