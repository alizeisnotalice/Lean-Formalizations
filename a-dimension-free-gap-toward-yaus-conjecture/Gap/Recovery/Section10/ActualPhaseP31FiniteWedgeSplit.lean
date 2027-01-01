module
public import Gap.Recovery.Section10.ActualPhaseP31WedgeNormalFinite
public import Gap.Recovery.Section10.ActualPhaseP29FiniteBound
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
variable (S:ActualPhaseP18Data P δ C hδ)

set_option maxHeartbeats 2000000 in
theorem phase_P31_finite_wedge_split {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
    (hTan:∀i∈P.indices,∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪Y i t x,x⟫_ℝ=0)
    {h:ℝ}(hh:0<h)(m:ℕ):
    let n:=(I k).dim;let τ:=weighted (I k).ρ;let g:=phaseOscillating (P:=P) φ
    let U i t:=gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel n) v (fun z=>(I k).ρ z*g i t z) y)
    let W i t x:=∫v in shortDyadicFraction h m*t..h*t,
      fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x
    let E i t x:=∑q∈Finset.range m,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ (I k).A (g i t) v x
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (‖bivector (Y i t x) (U i t x)‖^2)∂round n)≤
      2*(recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (‖Y i t x‖^2*‖W i t x‖^2)∂round n)+
        recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x)) (E i t x)‖^2)∂round n)):=by
  intro n τ g U W E
  let pair:=(I k).pair
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  choose NB hNB hNBE using fun (q i:ℕ)=>moving_phase_annulus_normal_borel hn pair
    (phaseOscillating_joint_measurable (P:=P) hφ.continuous.measurable i) (shortDyadicFraction_pos hh q)
  let E₀ i (z:ℝ×Amb n):=∑q∈Finset.range m,NB q i z
  have hE₀(i:ℕ):Measurable (E₀ i):=Finset.measurable_sum _ (fun q _=>hNB q i)
  have hEq(i:ℕ)(t:ℝ)(ht:0<t)(x:Amb n):E₀ i (t,x)=E i t x:=by
    unfold E₀ E g
    exact Finset.sum_congr rfl (fun q _=>hNBE q i t ht x)
  let D i (z:ℝ×Amb n):=ENNReal.ofReal (‖bivector (sphereBivector n z.2 (Y i z.1 z.2)) (E₀ i z)‖^2)
  have hD(i:ℕ)(hi:i∈P.indices):Measurable (D i):=
    phase_wedge_tensor_cost_measurable measurable_snd (hY i hi) (hE₀ i)
  let M i t:=∫⁻x,D i (t,x)∂round n
  let N i t:=∫⁻x,ENNReal.ofReal (‖Y i t x‖^2*‖W i t x‖^2)∂round n
  have hM(i:ℕ)(hi:i∈P.indices):Measurable (M i):=(hD i hi).lintegral_prod_right'
  have hME:recoveryBracket P.indices P.list.weight T M=recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x)) (E i t x)‖^2)∂round n):=by
    apply le_antisymm <;> apply recoveryBracket_mono_ae P.indices P.list.weight T <;> intro i hi <;>
      filter_upwards [Comparison.ae_time T] with t ht <;> apply le_of_eq <;> apply lintegral_congr <;>
      intro x <;> unfold D <;> rw [hEq i t ht.1 x]
  let R i t:=2*(M i t+N i t)
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=R) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T,hTan i hi] with t ht hTan'
    let m₀:Amb n→ℝ×Amb n:=fun x=>(t,x)
    have hm₀:Measurable m₀:=measurable_const.prodMk measurable_id
    have hNm:Measurable (D i ∘ m₀):=(hD i hi).comp hm₀
    change (∫⁻x,ENNReal.ofReal (‖bivector (Y i t x) (U i t x)‖^2)∂round n)≤
      2*((∫⁻x,(D i ∘ m₀) x∂round n)+(∫⁻x,ENNReal.ofReal (‖Y i t x‖^2*‖W i t x‖^2)∂round n))
    rw [←lintegral_add_left hNm,←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [round_support n,hTan'] with x hx hYtan
    have hSplit:=phase_weak_dyadic_killing_split hn pair (p k) (S.phaseOscillating_jet hφ i hi ht) hh ht.1 m x
    have hT:⟪U i t x,x⟫_ℝ=0:=proj_tangent hn hx _
    change sphereBivector n x (U i t x)=W i t x+E i t x at hSplit
    let a:=sphereBivector n x (Y i t x)
    have hP:‖bivector (Y i t x) (U i t x)‖^2≤2*(‖bivector a (E i t x)‖^2+‖Y i t x‖^2*‖W i t x‖^2):=by
      rw [←sphereBivector_wedge_norm_sq hn hx hYtan hT,hSplit,bivector_add_second]
      have ht:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (bivector a (W i t x)) (bivector a (E i t x))) 2
      have hp:‖bivector a (W i t x)‖^2≤‖Y i t x‖^2*‖W i t x‖^2:=by
        rw [bivector_norm_sq_gram,show ‖a‖^2=‖Y i t x‖^2 from sphereBivector_norm_sq_tangent hn hx hYtan]
        exact sub_le_self _ (sq_nonneg _)
      nlinarith only [ht,hp,sq_nonneg (‖bivector a (W i t x)‖-‖bivector a (E i t x)‖)]
    refine (ENNReal.ofReal_le_ofReal hP).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),ENNReal.ofReal_ofNat]
    unfold D Function.comp m₀
    dsimp only
    rw [hEq i t ht.1 x]
  · have hScale:recoveryBracket P.indices P.list.weight T R=
      2*recoveryBracket P.indices P.list.weight T (fun i t=>M i t+N i t):=by
      unfold recoveryBracket R
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
      ac_rfl
    rw [hScale,recoveryBracket_add _ _ _ hM,hME,add_comm]
end YauGap.Recovery
