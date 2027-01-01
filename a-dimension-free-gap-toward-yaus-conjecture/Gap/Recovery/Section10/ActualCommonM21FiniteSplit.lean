module
public import Gap.Recovery.Section10.ActualCommonM21FiniteNormal
public import Gap.Recovery.Section10.PhaseDyadicAnnulus
public import Gap.Recovery.ActualPhaseP31CommonTransport
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
set_option maxHeartbeats 2300000 in
theorem actual_common_M21_finite_split (hn:0<n)(pair:SmoothPair ρ A)(p:RoundDensityBounds ρ)
    (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(T:ℝ)
    (g:ℕ→ℝ→Amb n→ℝ)(dg:ℕ→ℝ→Amb n→Amb n)(W:ℕ→Amb n→ℝ)
    (hgm:∀i∈I,Measurable (Function.uncurry (g i)))(hW:∀i∈I,Charge (W i))
    (hg:∀i∈I,∀t∈Ioc 0 T,VolumeHOne (g i t) (dg i t))
    {h:ℝ}(hh:0<h)(N:ℕ):
    let τ:=weighted ρ
    let U i t:=gradS (fun y=>∫v in shortDyadicFraction h N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*g i t z) y)
    let P i t x:=∫v in shortDyadicFraction h N*t..h*t,
      fixedSpaceHeat n v (killingCurrent (weakChargeCurrent ρ A (dg i t))) x
    let E i t x:=∑q∈Finset.range N,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ A (g i t) v x
    recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i t x),U i t x⟫_ℝ)∂τ)≤
      2*(recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*‖P i t x‖^2)∂τ)+
        recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (E i t x))∂τ)):=by
  classical
  intro τ U P E
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let NB(q i:ℕ):ℝ×Amb n→RoundBivector n:=if hi:i∈I then
    Classical.choose (moving_phase_annulus_normal_borel hn pair (hgm i hi) (shortDyadicFraction_pos hh q)) else 0
  have hNB(q i:ℕ)(hi:i∈I):Measurable (NB q i):=by
    unfold NB
    rw [dif_pos hi]
    exact (Classical.choose_spec (moving_phase_annulus_normal_borel hn pair (hgm i hi) (shortDyadicFraction_pos hh q))).1
  have hNBE(q i:ℕ)(hi:i∈I)(t:ℝ)(ht:0<t)(x:Amb n):NB q i (t,x)=
      ∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,normalScoreVector n τ A (g i t) v x:=by
    unfold NB
    rw [dif_pos hi]
    exact (Classical.choose_spec (moving_phase_annulus_normal_borel hn pair (hgm i hi) (shortDyadicFraction_pos hh q))).2 t ht x
  let E₀ i (z:ℝ×Amb n):=∑q∈Finset.range N,NB q i z
  have hE₀(i:ℕ)(hi:i∈I):Measurable (E₀ i):=Finset.measurable_sum _ (fun q _=>hNB q i hi)
  have hEq(i:ℕ)(hi:i∈I)(t:ℝ)(ht:0<t)(x:Amb n):E₀ i (t,x)=E i t x:=by
    unfold E₀ E
    exact Finset.sum_congr rfl (fun q _=>hNBE q i hi t ht x)
  have hA:Continuous (fun z:Amb n×RoundBivector n=>roundBivectorStressQuad n A z.1 z.2):=by
    unfold roundBivectorStressQuad
    have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=
      ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
    have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
    have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement A q.1)):=
      continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
    exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)
  let M i t:=∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (E₀ i (t,x)))∂τ
  let R i t:=∫⁻x,ENNReal.ofReal (W i x*‖P i t x‖^2)∂τ
  have hM(i:ℕ)(hi:i∈I):Measurable (M i):=
    (((hW i hi).meas.comp measurable_snd).mul (hA.measurable.comp
      (measurable_snd.prodMk (hE₀ i hi)))).ennreal_ofReal.lintegral_prod_right'
  have hME:recoveryBracket I m T M=recoveryBracket I m T
      (fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (E i t x))∂τ):=by
    apply le_antisymm <;> apply recoveryBracket_mono_ae I m T <;> intro i hi <;>
      filter_upwards [Comparison.ae_time T] with t ht <;> apply le_of_eq <;> apply lintegral_congr <;>
      intro x <;> change _ = _ <;> rw [hEq i hi t ht.1 x]
  let Z i t:=2*(M i t+R i t)
  refine (recoveryBracket_mono_ae I m T (G:=Z) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    let D i (z:ℝ×Amb n):=ENNReal.ofReal (W i z.2*roundBivectorStressQuad n A z.2 (E₀ i z))
    have hD:Measurable (D i):= (((hW i hi).meas.comp measurable_snd).mul (hA.measurable.comp
      (measurable_snd.prodMk (hE₀ i hi)))).ennreal_ofReal
    let m₀:Amb n→ℝ×Amb n:=fun x=>(t,x)
    have hm₀:Measurable m₀:=measurable_const.prodMk measurable_id
    have hNm:Measurable (D i ∘ m₀):=hD.comp hm₀
    change (∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i t x),U i t x⟫_ℝ)∂τ)≤
      2*((∫⁻x,(D i ∘ m₀) x∂τ)+(∫⁻x,ENNReal.ofReal (W i x*‖P i t x‖^2)∂τ))
    rw [←lintegral_add_left hNm,←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hW₀:0≤W i x:=(hW i hi).pos x hx
    have hSplit:=phase_weak_dyadic_killing_split hn pair p (hg i hi t ht) hh ht.1 N x
    have hT:⟪U i t x,x⟫_ℝ=0:=proj_tangent hn hx _
    have hQuad:=roundBivectorStressQuad_at_tangent hn pair hx hT
    change sphereBivector n x (U i t x)=P i t x+E i t x at hSplit
    rw [hSplit] at hQuad
    have h:=mul_le_mul_of_nonneg_left (hQuad.symm.le.trans
      (roundBivectorStressQuad_split hn pair hx (P i t x) (E i t x))) hW₀
    change ENNReal.ofReal (W i x*⟪A x (U i t x),U i t x⟫_ℝ)≤
      2*(ENNReal.ofReal (W i x*roundBivectorStressQuad n A x (E₀ i (t,x)))+ENNReal.ofReal (W i x*‖P i t x‖^2))
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [show W i x*(2*(‖P i t x‖^2+roundBivectorStressQuad n A x (E i t x)))=
      2*(W i x*roundBivectorStressQuad n A x (E i t x)+W i x*‖P i t x‖^2) by ring,
      ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),ENNReal.ofReal_add
        (mul_nonneg hW₀ (roundBivectorStressQuad_nonneg_le_norm hn pair hx _).1)
        (mul_nonneg hW₀ (sq_nonneg _)),ENNReal.ofReal_ofNat,←hEq i hi t ht.1 x]
  · have hScale:recoveryBracket I m T Z=2*recoveryBracket I m T (fun i t=>M i t+R i t):=by
      unfold recoveryBracket Z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
      ac_rfl
    rw [hScale,recoveryBracket_add _ _ _ hM,hME,add_comm]
end YauGap.Recovery
