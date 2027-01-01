module
public import Gap.Recovery.Section10.ActualCommonM21FiniteSplit
public import Gap.Recovery.Section10.ActualCommonM21TransportUnscaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_finite_joint {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(Q:ℕ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hT:∀i∈I,2*T≤(Q i).U)(hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:ℕ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i,Transport.Range (Q i) c C T)(J:∀i,ActualP31CommonJet (B i) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M K:ℝ}(hM:0≤M)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)
      (hFin:∀i∈I,sourceCost (Q i) T (actualP31CommonDerivative (J i))≠⊤)
      (hCost:(∑i∈I,m i*sourceCost (Q i) T (actualP31CommonDerivative (J i)))≤ENNReal.ofReal K)(N:ℕ),
      recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*⟪A x
        (gradS (fun y=>∫v in shortDyadicFraction h N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*(J i).val t z) y) x),
        gradS (fun y=>∫v in shortDyadicFraction h N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*(J i).val t z) y) x⟫_ℝ)∂weighted ρ)≤
      2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M)):=by
  obtain ⟨D,hD,hNorm⟩:=actual_common_M21_finite_normal hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι I m Q hs hT hSmall W hW hWL f hf hfB hSupp B J h hh M K hM hK hAngle hFin hCost N
  let τ:=weighted ρ
  have hSquare:∀v,f v^2∈Icc 0 1:=fun v=>⟨sq_nonneg _,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hfB v) 2⟩
  have hSqSupp:∀v,f v^2≠0→c≤v∧v≤C:=fun v hv=>hSupp v (fun hz=>hv (by simp [hz]))
  have hNorm₀:=hNorm hn I m Q hs hT hSmall W hW hWL (hf.pow 2) hSquare hSqSupp hh hM hAngle N
  have hE(i:ℕ)(hi:i∈I)(t:ℝ)(ht:t∈Ioc 0 T): (J i).val t=ᵐ[τ]commonM21Weight (Q i) (W i) (fun v=>f v^2) t:=by
    filter_upwards [(J i).val_eq t ht,hWL i hi] with x hx hw
    rw [hx]
    unfold commonM21Weight commonScaleFactor
    rw [hw]
  have hN:(recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
          normalScoreVector n τ A ((J i).val t) l x))∂τ))≤ENNReal.ofReal (D*s*h^(49/100:ℝ)*M):=by
    refine (recoveryBracket_mono_ae I m T ?_).trans hNorm₀
    intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    apply le_of_eq
    apply lintegral_congr
    intro x
    congr 3
    apply Finset.sum_congr rfl
    intro q hq
    apply intervalIntegral.integral_congr
    intro l hl
    unfold normalScoreVector
    dsimp only
    congr 1
    apply integral_congr_ae
    filter_upwards [hE i hi t ht] with y hy
    rw [hy]
  have hP:(recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*‖∫v in shortDyadicFraction h N*t..h*t,
      fixedSpaceHeat n v (killingCurrent (weakChargeCurrent ρ A ((J i).grad t))) x‖^2)∂τ))≤
      ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K:=by
    unfold recoveryBracket
    refine le_trans (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (common_M21_unscaled_transport (B i) (J i) hfB (hW i hi) (hWL i hi) (hFin i hi) hh N)) ?_
    calc
      _ = (ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent)))*
        ∑i∈I,m i*sourceCost (Q i) T (actualP31CommonDerivative (J i)) := by
          rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl hCost
  exact (actual_common_M21_finite_split hn pair p I m T (fun i=>(J i).val) (fun i=>(J i).grad) W
    (fun i _=>(J i).measurable_val) hW (fun i _ t ht=>(J i).weak t ht) hh.1 N).trans
    (mul_le_mul' le_rfl (add_le_add hP hN))
end YauGap.Recovery
