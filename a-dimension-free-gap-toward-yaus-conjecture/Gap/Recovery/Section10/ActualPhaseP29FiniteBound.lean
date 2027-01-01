module
public import Gap.Recovery.Section10.ActualPhaseP29FiniteCost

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

namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

set_option maxHeartbeats 2000000 in
theorem phase_finite_gradient_bracket_split {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    {h:ℝ}(hh:0<h)(m:ℕ):
    let n:=(I k).dim;let τ:=weighted (I k).ρ;let g:=phaseOscillating (P:=P) φ
    let V:=S.second.enlargedValue
    let U i t:=gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel n) v (fun z=>(I k).ρ z*g i t z) y)
    let W i t x:=∫v in shortDyadicFraction h m*t..h*t,
      fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x
    let E i t x:=∑q∈Finset.range m,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ (I k).A (g i t) v x
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (V i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)∂τ)≤
      2*(recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (V i t x*‖W i t x‖^2)∂τ)+
        recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I k).A x (E i t x))∂τ)):=by
  intro n τ g V U W E
  let pair:=(I k).pair
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  choose NB hNB hNBE using fun (q i:ℕ)=>moving_phase_annulus_normal_borel hn pair
    (phaseOscillating_joint_measurable (P:=P) hφ.continuous.measurable i) (shortDyadicFraction_pos hh q)
  let E₀ i (z:ℝ×Amb n):=∑q∈Finset.range m,NB q i z
  have hE₀(i:ℕ):Measurable (E₀ i):=Finset.measurable_sum _ (fun q _=>hNB q i)
  have hEq(i:ℕ)(t:ℝ)(ht:0<t)(x:Amb n):E₀ i (t,x)=E i t x:=by
    unfold E₀ E g
    exact Finset.sum_congr rfl (fun q _=>hNBE q i t ht x)
  have hA:Continuous (fun z:Amb n×RoundBivector n=>roundBivectorStressQuad n (I k).A z.1 z.2):=by
    unfold roundBivectorStressQuad
    have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=
      ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
    have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
    have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement (I k).A q.1)):=
      continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
    exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)
  let M i t:=∫⁻x,ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I k).A x (E₀ i (t,x)))∂τ
  let N i t:=∫⁻x,ENNReal.ofReal (V i t x*‖W i t x‖^2)∂τ
  have hM(i:ℕ)(hi:i∈P.indices):Measurable (M i):=
    ((S.second.enlarged_value_measurable i hi).mul (hA.measurable.comp
      (measurable_snd.prodMk (hE₀ i)))).ennreal_ofReal.lintegral_prod_right'
  have hME:recoveryBracket P.indices P.list.weight T M=recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I k).A x (E i t x))∂τ):=by
    apply le_antisymm <;> apply recoveryBracket_mono_ae P.indices P.list.weight T <;> intro i hi <;>
      filter_upwards [Comparison.ae_time T] with t ht <;> apply le_of_eq <;> apply lintegral_congr <;>
      intro x <;> change _ = _ <;> rw [hEq i t ht.1 x]
  let R i t:=2*(M i t+N i t)
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=R) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    let D i (z:ℝ×Amb n):=ENNReal.ofReal (V i z.1 z.2*roundBivectorStressQuad n (I k).A z.2 (E₀ i z))
    have hD:Measurable (D i):= ((S.second.enlarged_value_measurable i hi).mul (hA.measurable.comp
      (measurable_snd.prodMk (hE₀ i)))).ennreal_ofReal
    let m₀:Amb n→ℝ×Amb n:=fun x=>(t,x)
    have hm₀:Measurable m₀:=measurable_const.prodMk measurable_id
    have hNm:Measurable (D i ∘ m₀):=hD.comp hm₀
    change (∫⁻x,ENNReal.ofReal (V i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)∂τ)≤
      2*((∫⁻x,(D i ∘ m₀) x∂τ)+(∫⁻x,ENNReal.ofReal (V i t x*‖W i t x‖^2)∂τ))
    rw [←lintegral_add_left hNm,←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hV₀:0≤V i t x:=(S.phaseEnlarged_bounds i hi t x).1
    have hSplit:=phase_weak_dyadic_killing_split hn pair (p k) (S.phaseOscillating_jet hφ i hi ht) hh ht.1 m x
    have hT:⟪U i t x,x⟫_ℝ=0:=proj_tangent hn hx _
    have hQuad:=roundBivectorStressQuad_at_tangent hn pair hx hT
    change sphereBivector n x (U i t x)=W i t x+E i t x at hSplit
    rw [hSplit] at hQuad
    have h:=mul_le_mul_of_nonneg_left (hQuad.symm.le.trans
      (roundBivectorStressQuad_split hn pair hx (W i t x) (E i t x))) hV₀
    change ENNReal.ofReal (V i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)≤
      2*(ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I k).A x (E₀ i (t,x)))+ENNReal.ofReal (V i t x*‖W i t x‖^2))
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [show V i t x*(2*(‖W i t x‖^2+roundBivectorStressQuad n (I k).A x (E i t x)))=
      2*(V i t x*roundBivectorStressQuad n (I k).A x (E i t x)+V i t x*‖W i t x‖^2) by ring,
      ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),ENNReal.ofReal_add
        (mul_nonneg hV₀ (roundBivectorStressQuad_nonneg_le_norm hn pair hx _).1)
        (mul_nonneg hV₀ (sq_nonneg _)),ENNReal.ofReal_ofNat,←hEq i t ht.1 x]
  · have hScale:recoveryBracket P.indices P.list.weight T R=
      2*recoveryBracket P.indices P.list.weight T (fun i t=>M i t+N i t):=by
      unfold recoveryBracket R
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
      ac_rfl
    rw [hScale,recoveryBracket_add _ _ _ hM,hME,add_comm]
end ActualPhaseP18Data
end YauGap.Recovery
