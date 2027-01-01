module
public import R604.HelperNormalizedDerivativeTransfer
public import R604.HelperJointPsiAlternative
public import R604.HelperAugmentedPsiSingleton
public import R604.ActualSmoothL2Upper

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_jointPsiAlternative_term_upper_class (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→∀(I:Fin K→Fin s→Finset (Fin d)) (J:Fin d→Fin K)
      (S:Finset (Fin K))(B:ℝ)(hB:1≤B)(w:Fin d→Ambient (n+1))(c:Fin d→ℝ)(f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume, ENNReal.ofReal ‖actualBoundedMultiplier (jointPsiAlternativeTerm Ψ I J S B hB w c) f x‖≤
         ENNReal.ofReal (C*(M+1)^(d+1)*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
  obtain ⟨N,C,hC,H⟩:=jointPsiFormalKernel_uniform_class (s:=s) (d:=d) ((d:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  refine ⟨N,2*C*(2:ℝ)^d,by positivity,fun Ψ M hM hΨ I J S B hB w c f=>?_⟩
  let L:=alternativeTermList I S
  let K0:=jointPsiSubstitutionKernel Ψ L B hB
  let c0:=alternativeTermCoeff J S c
  let v:=fun i=>c0 i • w i
  have hK:kernelDyadicConstant K0≤C*(M+1)^(d+1)*B^N:=by
    apply H Ψ M hM hΨ (formalSubsetSum L) B hB
    intro i
    exact formalSubsetSum_norm L i
  change ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (formalKernelSymbol (formalLinear v) K0) f x‖≤_
  filter_upwards [formalKernel_L2_actual v K0 f,formalKernel_l2_integrable_bound v K0 f,
    actual_group_labels_scaled_le ({()}:Finset Unit) (fun _=>v) (fun _=>w) (fun _=>c0) (fun _ _ _=>rfl) f] with x hx hK0 hSc
  rw [hx]
  apply hK0.2.trans
  apply mul_le_mul' _ hSc
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤2*(C*(M+1)^(d+1)*B^N*(2:ℝ)^d):=by gcongr
    _=_:=by ring

end
end R604
