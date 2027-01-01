module
public import Gap.Recovery.Section10.ActualPhaseEnlargedHeat
public import Gap.Endpoint.PositivePrimitiveReal
public import Gap.Recovery.Section10.ActualPhaseAnnulusTraceWeighted

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

set_option maxHeartbeats 2000000 in
theorem selected_enlarged_real_heat_uniform
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ H>0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)(hδ₁:δ≤1)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
      {b:ℝ}(hb:b∈Ioc 0 1),
      ∀ᵐx∂round (I k).dim,Endpoint.roundHeatPrimitive (I k).dim (b*t)
        ((I k).ρ*(S.second.enlargedValue i t)) x≤H*r.s k:=by
  obtain ⟨A,hA,hHeat⟩:=selected_enlarged_actual_heat L j hj c hc hK
  refine ⟨2*A,by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S hδ₁ i hi t ht b hb
  let n:=(I k).dim
  let V:=S.second.enlargedValue i t
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<r.s k:=r.scale_pos k
  have hpos:∀ᵐx∂round n,0≤((I k).ρ*V) x:=by
    filter_upwards [round_support n] with x hx
    change 0≤(I k).ρ x*(activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2)
    exact mul_nonneg ((p k).lower_pos.le.trans ((p k).lower_le x hx))
      (add_nonneg (activationEnlargement_between K (P.ctx i t x)).1 (sq_nonneg _))
  have hEq:(I k).ρ*V = r.s k • (fun y=>(I k).ρ y*V y/r.s k):=by
    funext x
    change _ = r.s k*((I k).ρ x*V x/r.s k)
    field_simp [hs.ne'] <;> rfl
  have hpow:b^(49/100:ℝ)≤1:=Real.rpow_le_one hb.1.le hb.2 (by norm_num)
  filter_upwards [hHeat I r p Nmin hJ P IN S i hi ht hb,round_support n] with x hx hxs
  apply real_primitive_le_of_positive_heat hn hpos (mul_pos hb.1 ht.1) (by positivity) hxs
  rw [hEq,positiveHeatPrimitive_smul n hs.le]
  refine (mul_le_mul' le_rfl hx).trans ?_
  rw [←ENNReal.ofReal_mul hs.le]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_nonneg hs.le (mul_nonneg hA.le (show 0≤2-b^(49/100:ℝ)-δ by linarith))]
end YauGap.Recovery
