module
public import Gap.Recovery.Section10.PhaseTransportWeakPrimitive
public import Gap.Recovery.Section10.ActualPhaseOscillatingCurrentTail
public import Gap.Recovery.Section10.ActualPhaseEnlargedHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data

set_option maxHeartbeats 2000000 in
theorem selected_phase_P29_transport_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ H>0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)(hδ₁:δ≤1)
      {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
      {b a D:ℝ}(hb:b∈Ioc 0 1)(ha:0<a)(hal:a≤b*t)(ht₁:t≤1)(hD:0≤D)
      (hDual:∀Y:Amb (I k).dim→Amb (I k).dim,ContDiff ℝ ∞ Y→
        (∀x,‖x‖=Real.sqrt (I k).dim→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair (I k).dim (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)) Y)^2≤
          D*roundFieldCost (I k).dim (b*t) Y),
      let n:=(I k).dim;let s:=r.s k;let τ:=weighted (I k).ρ
      ∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*
        ‖∫v in a..b*t,fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x‖^2)∂τ
        ≤ENNReal.ofReal (H*s*D):=by
  obtain ⟨A,hA,hHeat⟩:=selected_enlarged_actual_heat L j hj c hc hK
  let H:=40*A/(1-Real.exp (-1))
  have hExp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨H,div_pos (by positivity) hExp,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S hδ₁ φ hφ i hi t ht b a D hb ha hal ht₁ hD hDual n s τ
  let pair:=(I k).pair
  let V:=S.second.enlargedValue i t
  let R:=weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)
  let W:=(I k).ρ*V
  let Z:=fun x=>∫v in a..b*t,fixedSpaceHeat n v (killingCurrent R) x
  have hs:0<s:=r.scale_pos k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hl:0<b*t:=mul_pos hb.1 ht.1
  have hla:b*t≤1:=(mul_le_mul_of_nonneg_right hb.2 ht.1.le).trans (by simpa using ht₁)
  have hVm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  have hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc (0:ℝ) 2:=by
    intro x hx
    have hψ:=activationEnlargement_between K (P.ctx i t x)
    have hF:=(S.second.fields i hi).2.2.2.2.1 (t,x)
    change 0≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2∧activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2≤2
    exact ⟨add_nonneg hψ.1 (sq_nonneg _),by linarith only [hψ.2,(pow_le_one₀ hF.1 hF.2 : (S.second.F i (t,x))^2≤1)]⟩
  have hV₀:0≤ᵐ[τ] V:=pair.2.2.1.2.1.mono fun x hx=>(hVB x hx).1
  have hW₀:0≤ᵐ[round n] W:=(round_support n).mono fun x hx=>mul_nonneg (pair.2.2.2 x hx).1.le (hVB x hx).1
  have hW:Integrable W (round n):=Integrable.of_bound
    (pair.1.continuous.measurable.mul hVm).aestronglyMeasurable (2*(p k).upper)
    ((round_support n).mono fun x hx=>by
      change ‖(I k).ρ x*V x‖≤_
      rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le,Real.norm_of_nonneg (hVB x hx).1]
      exact (mul_le_mul ((p k).le_upper x hx) (hVB x hx).2 (hVB x hx).1
        ((pair.2.2.2 x hx).1.le.trans ((p k).le_upper x hx))).trans_eq (by ring))
  have hEq:W=s•(fun y=>(I k).ρ y*V y/s):=by
    funext x
    change _=s*((I k).ρ x*V x/s)
    field_simp [hs.ne'] <;> rfl
  have hPow:b^(49/100:ℝ)≤1:=Real.rpow_le_one hb.1.le hb.2 (by norm_num)
  have hJ':∀ᵐx∂round n,positiveHeatPrimitive n (b*t) W x≤ENNReal.ofReal (2*A*s):=by
    filter_upwards [hHeat I r p Nmin hJ P IN S i hi ht hb] with x hx
    rw [hEq,positiveHeatPrimitive_smul n hs.le]
    refine (mul_le_mul' le_rfl hx).trans ?_
    rw [←ENNReal.ofReal_mul hs.le]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_nonneg hs.le (mul_nonneg hA.le (show 0≤2-b^(49/100:ℝ)-δ by linarith))]
  have hR:MemLp R 2 (round n):=weak_current_memLp pair (p k) (S.phaseOscillating_jet hφ i hi ht).2.1
  have hCost:=phase_transport_weak_primitive (I k).dim_ge ha hal hla hD (by positivity :0≤2*A*s) hR
    (fun Y hY hy=>hDual Y hY hy) hW hW₀ hJ'
  obtain ⟨U,hU,hUE,_⟩:=phase_fixedSpace_annulus_energy hn ha hal (phase_killingCurrent_memLp hn hR)
  have hZeq:Z=ᵐ[τ] U:=pair.2.2.1.2.1.mono fun x hx=>(hUE x hx).symm
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hVi:Integrable V τ:=(MemLp.of_bound hVm.aestronglyMeasurable 2
    (pair.2.2.1.2.1.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (hVB x hx).1];exact (hVB x hx).2):MemLp V 2 τ).integrable (by norm_num)
  obtain ⟨M,hM⟩:=norm_ae_bounded_round pair.2.2.1.2.1 (hU.continuous.norm.pow 2).continuousOn
  have hInt:Integrable (fun x=>V x*‖Z x‖^2) τ:=
    (hVi.mul_bdd (hU.continuous.norm.pow 2).aestronglyMeasurable hM).congr
      (hZeq.mono fun x hx=>by change V x*‖U x‖^2=V x*‖Z x‖^2;rw [hx])
  have hPos:0≤ᵐ[τ] fun x=>V x*‖Z x‖^2:=hV₀.mono fun x hx=>mul_nonneg hx (sq_nonneg _)
  change (∫⁻x,ENNReal.ofReal (V x*‖Z x‖^2)∂τ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hPos,weighted_integral_eq_mul pair]
  apply ENNReal.ofReal_le_ofReal
  have he:(∫x,(I k).ρ x*(V x*‖Z x‖^2)∂round n)=∫x,W x*‖Z x‖^2∂round n:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by unfold W;change _=((I k).ρ x*V x)*‖Z x‖^2;ring
  rw [he]
  exact hCost.trans_eq (by unfold H;ring)
end YauGap.Recovery
