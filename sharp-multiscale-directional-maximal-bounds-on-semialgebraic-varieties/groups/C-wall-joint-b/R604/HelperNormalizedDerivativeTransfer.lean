module
public import R604.HelperJointPsiUniformClass
@[expose] public section
namespace R604
open Set MeasureTheory Metric FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_normalized_term_derivative_transfer (s d N:ℕ):
    ∃A:ℝ,0≤A∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→
      ∀(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(p:Fin d→Bool),
        jointPsiDerivativeClass (normalizedTermPacket Ψ I B hB p) N
          (A*(M+1)^(d+1)*(2*B)^N):=by
  obtain ⟨A,hA,H⟩:=jointPsiFormal_uniform_class (s:=s) (d:=d) N ((d:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  refine ⟨A,hA,fun Ψ M hM hΨ I B hB p j hj y=>?_⟩
  let F:=jointPsiFormalPacket Ψ (formalSubsetSum I) B hB
  let L:Ambient d→L[ℝ] Ambient d:=(psiDilateMap d (2*B)).comp (psiReflection p)
  have heq:(normalizedTermPacket Ψ I B hB p:Ambient d→ℂ)=Function.comp (F:Ambient d→ℂ) L:=by
    funext x;rfl
  rw [heq,L.iteratedFDeriv_comp_right (F.smooth ⊤) y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hL:‖L‖≤2*B:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro x
    change ‖(2*B) • psiReflection p x‖≤_
    rw [norm_smul,psiReflection_norm,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤2*B)]
  have hP:‖L‖^j≤(2*B)^N:=
    (pow_le_pow_left₀ (norm_nonneg _) hL j).trans (pow_le_pow_right₀ (by linarith) hj)
  exact mul_le_mul (H Ψ M hM hΨ _ B hB (formalSubsetSum_norm I) j hj (L y)) hP (by positivity) (by positivity)

theorem actual_unitPsi_kernel_class (s:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→
      jointPsiKernelBound Ψ≤ENNReal.ofReal (C*(M+1)):=by
  obtain ⟨N,C,hC,H⟩:=actual_kernel_uniform_compact s
  let R:ℝ:=(s:ℝ)+1
  have hR:1≤R:=by dsimp [R];linarith [Nat.cast_nonneg (α:=ℝ) s]
  refine ⟨N,2*C*R^N*(2:ℝ)^s,by positivity,fun Ψ M hM hBox hD=>?_⟩
  have hSupp:tsupport (Ψ:Ambient s→ℂ)⊆closedBall 0 R:=by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have H:=hBox y hy
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_:Fin s,(1:ℝ):=Finset.sum_le_sum fun i _=>by rw [←sq_abs];nlinarith [H i,abs_nonneg (y i)]
      _=(s:ℝ):=by simp
      _≤R^2:=by dsimp [R];nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have hK:=H Ψ R M hR hM hSupp hD
  unfold jointPsiKernelBound
  have hConv:(2:ℝ≥0∞)*ENNReal.ofReal (kernelDyadicConstant (𝓕⁻ Ψ)*(2:ℝ)^s)=ENNReal.ofReal (2*(kernelDyadicConstant (𝓕⁻ Ψ)*(2:ℝ)^s)):=by simp only [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  rw [hConv]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤2*(C*R^N*(M+1)*(2:ℝ)^s):=by
      gcongr
      exact hK.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _=_:=by ring

end
end R604
