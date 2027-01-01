module
public import Gap.Recovery.Section10.ActualPhaseResidualMultiplier
public import Gap.Endpoint.MarkerSubtimeAngular

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- The true Borel enlarged V has the actual positive heat bound for
all shorter times, with the same uniform P19 constant. -/
theorem selected_enlarged_actual_heat
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ H>0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
      {b:ℝ}(hb:b∈Ioc 0 1),
      ∀ᵐx∂round (I k).dim,positiveHeatPrimitive (I k).dim (b*t)
        (fun y=>(I k).ρ y*S.second.enlargedValue i t y/r.s k) x≤
          ENNReal.ofReal (H*(b^(49/100:ℝ)+δ)):=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_jets L j hj c hc hK
  refine ⟨H+1,by linarith,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S i hi t ht b hb
  let n:=(I k).dim
  let U:=S.second.domain i t
  let W:=S.second.W i t
  have hW:W=ᵐ[weighted (I k).ρ] P.sec10w i t:=by
    change W=ᵐ[weighted (I k).ρ] (fun x=>activationWeight K (P.ctx i t x))
    exact (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨w,hw,hIn,hF,hCost⟩:=hHeat I r p Nmin hJ P IN i hi ht W hW hδ
  have he:(fun y=>(I k).ρ y*S.second.enlargedValue i t y/r.s k)=ᵐ[round n]
      fun y=>(I k).ρ y*(P.sec10Psi i t y+(roundH2Value U y)^2)/r.s k:=by
    filter_upwards [((S.second.fields i hi).2.2.2.2.2.2.2 t).1] with y hy
    change (I k).ρ y*(P.sec10Psi i t y+(S.second.F i (t,y))^2)/r.s k=_
    change roundH2Value U y=S.second.F i (t,y) at hy
    rw [hy]
  filter_upwards [round_support n] with x hx
  rw [positiveHeatPrimitive_ae_eq he]
  exact ((hCost x hx).2.2.2.2.2 b hb).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (Real.rpow_nonneg hb.1.le _) hδ.le)))

end YauGap.Recovery
