module
public import R604.HelperSignSymbol
public import R604.ActualFormalKernelL2Physical

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def actualPsiArguments {n s:ℕ}(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n):Ambient s:=
  (formalLinear (fun i=>r i • v i)).adjoint ξ

theorem actualPsiArguments_coord {n s:ℕ}(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n)(i:Fin s):
    actualPsiArguments v r ξ i=r i*⟪ξ,v i⟫_ℝ:=by
  unfold actualPsiArguments
  rw [formalLinear_adjoint_coord,inner_smul_right]

def actualJointPsiSymbol {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(r:Fin s→ℝ):BoundedFrequencySymbol n where
  value ξ:=Ψ (actualPsiArguments v r ξ)
  measurable:=Ψ.continuous.measurable.comp ((formalLinear (fun i=>r i • v i)).adjoint.continuous.measurable)
  bound:=SchwartzMap.seminorm ℝ 0 0 Ψ
  bounded ξ:=SchwartzMap.norm_le_seminorm ℝ Ψ _

def actualAugmentedPsiSymbol {n s q:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(u:Fin q→Ambient n)(r:Fin s→ℝ):
    BoundedFrequencySymbol n:=(actualJointPsiSymbol Ψ v r).mul (actualDirectionalSignProduct u)

theorem actualAugmentedPsiSymbol_value {n s q:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(u:Fin q→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n):
    (actualAugmentedPsiSymbol Ψ v u r).value ξ=
      Ψ (WithLp.toLp 2 (fun i=>r i*⟪ξ,v i⟫_ℝ))*∏j:Fin q,actualComplexSign ⟪ξ,u j⟫_ℝ:=by
  change Ψ (actualPsiArguments v r ξ)*(actualDirectionalSignProduct u).value ξ=_
  have h:actualPsiArguments v r ξ=WithLp.toLp 2 (fun i=>r i*⟪ξ,v i⟫_ℝ):=by ext i;exact actualPsiArguments_coord v r ξ i
  rw [h,actualDirectionalSignProduct_value]

theorem actualJointPsiSymbol_as_formal {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n):
    (actualJointPsiSymbol Ψ v r).value ξ=(formalKernelSymbol (formalLinear (fun i=>r i • v i)) (𝓕⁻ Ψ)).value ξ:=by
  change Ψ (actualPsiArguments v r ξ)=(𝓕 (𝓕⁻ Ψ)) ((formalLinear (fun i=>r i • v i)).adjoint ξ)
  rw [fourier_fourierInv_eq]
  rfl

theorem actualBoundedMultiplier_symbol_congr {n:ℕ}(m l:BoundedFrequencySymbol n)
    (h:∀ξ,m.value ξ=l.value ξ)(f:AmbientL2 n):actualBoundedMultiplier m f=actualBoundedMultiplier l f:=by
  let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
  apply F.injective
  apply Lp.ext
  filter_upwards [actualBoundedMultiplier_fourier_ae m f,actualBoundedMultiplier_fourier_ae l f] with ξ hm hl
  change ((𝓕 (actualBoundedMultiplier m f)):AmbientL2 n) ξ=((𝓕 (actualBoundedMultiplier l f)):AmbientL2 n) ξ
  rw [hm,hl,h]

theorem actualJointPsi_physical {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(r:Fin s→ℝ)(f:AmbientL2 (n+1)):
    (actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]
      formalPhysicalConv (fun i=>r i • v i) (𝓕⁻ Ψ) f:=by
  rw [actualBoundedMultiplier_symbol_congr _ _ (actualJointPsiSymbol_as_formal Ψ v r)]
  exact formalKernel_L2_actual _ _ _

theorem actualAugmentedPsi_physical {n s q:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(u:Fin q→Ambient (n+1))(r:Fin s→ℝ)(f:AmbientL2 (n+1)):
    (actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ v u r) f:Ambient (n+1)→ℂ)=ᵐ[volume]
      formalPhysicalConv (fun i=>r i • v i) (𝓕⁻ Ψ) (actualBoundedMultiplier (actualDirectionalSignProduct u) f):=by
  unfold actualAugmentedPsiSymbol
  rw [actualBoundedMultiplier_mul_comp]
  exact actualJointPsi_physical Ψ v r _

end
end R604
