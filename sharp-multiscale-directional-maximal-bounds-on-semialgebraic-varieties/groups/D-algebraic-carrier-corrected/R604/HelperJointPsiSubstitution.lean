module
public import R604.HelperJointPsiKernel

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

/-- A unit-box cutoff; every compactly supported smooth Ψ can be put
in this class by a single fixed dilation, independent of label/radius. -/
def JointPsiUnitSupport {s:ℕ}(Ψ:AmbientPacket s):Prop:=
  ∀y:Ambient s,Ψ y≠0→∀i:Fin s,|y i|≤1

def jointPsiSubstitutionKernel {s d:ℕ}(Ψ:AmbientPacket s)(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B):AmbientPacket d:=
  𝓕⁻ (jointPsiFormalPacket Ψ (formalSubsetSum I) B hB)

def jointPsiSubstitutionOp {n s d:ℕ}(Ψ:AmbientPacket s)(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)
    (w:Fin d→Ambient n)(c:Fin d→ℝ):BoundedFrequencySymbol n:=
  formalKernelSymbol (formalLinear (fun j=>c j • w j)) (jointPsiSubstitutionKernel Ψ I B hB)

theorem jointPsiSubstitutionOp_value {n s d:ℕ}(Ψ:AmbientPacket s)(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)
    (w:Fin d→Ambient n)(c:Fin d→ℝ)(ξ:Ambient n):
    (jointPsiSubstitutionOp Ψ I B hB w c).value ξ=
      Ψ (WithLp.toLp 2 (fun i=>∑j∈I i,c j*⟪ξ,w j⟫_ℝ))*
        ∏j:Fin d,smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ)):=by
  change (𝓕 (𝓕⁻ (jointPsiFormalPacket Ψ (formalSubsetSum I) B hB))) ((formalLinear (fun j=>c j • w j)).adjoint ξ)=_
  rw [fourier_fourierInv_eq,jointPsiFormalPacket_apply,jointPsiFormalValue]
  have hEq:jointPsiLinearMap (formalSubsetSum I) ((formalLinear (fun j=>c j • w j)).adjoint ξ)=
      WithLp.toLp 2 (fun i=>∑j∈I i,c j*⟪ξ,w j⟫_ℝ):=by
    ext i
    rw [jointPsiLinearMap_coord,formalSubsetSum_apply]
    simp only [formalLinear_adjoint_coord,inner_smul_right,RCLike.conj_to_real]
  rw [hEq]
  simp only [formalLinear_adjoint_coord,inner_smul_right,RCLike.conj_to_real]

theorem jointPsiSubstitutionOp_good {n s d:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)
    (ξ:Ambient n)(v:Fin s→Ambient n)(r:Fin s→ℝ)
    (hExp:∀i,r i • v i=∑j∈I i,c j • w j)
    (hGood:∀j:Fin d,∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|):
    (jointPsiSubstitutionOp Ψ I B hB w c).value ξ=(actualJointPsiSymbol Ψ v r).value ξ:=by
  rw [jointPsiSubstitutionOp_value]
  have H:∀i,r i*⟪ξ,v i⟫_ℝ=∑j∈I i,c j*⟪ξ,w j⟫_ℝ:=by
    intro i
    have h:=congrArg (fun y:Ambient n=>⟪ξ,y⟫_ℝ) (hExp i)
    simpa only [inner_sum,inner_smul_right,RCLike.conj_to_real] using h
  simp_rw [←H]
  have hv:actualPsiArguments v r ξ=WithLp.toLp 2 (fun i=>r i*⟪ξ,v i⟫_ℝ):=by ext i;exact actualPsiArguments_coord v r ξ i
  change Ψ (WithLp.toLp 2 (fun i=>r i*⟪ξ,v i⟫_ℝ))*_ = Ψ (actualPsiArguments v r ξ)
  rw [hv]
  by_cases hz:Ψ (WithLp.toLp 2 (fun i=>r i*⟪ξ,v i⟫_ℝ))=0
  · rw [hz,zero_mul]
  · have hNZ:∀i,|r i*⟪ξ,v i⟫_ℝ|≤1:=hΨ _ hz
    have H1:∀j:Fin d,smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ))=1:=by
      intro j
      obtain ⟨i,hi⟩:=hGood j
      apply smoothExtraCutoff_one
      have hp:0<B:=by linarith
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      calc
        _≤B⁻¹*(B*|r i*⟪ξ,v i⟫_ℝ|):=mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
        _=|r i*⟪ξ,v i⟫_ℝ|:=by field_simp
        _≤1:=hNZ i
    rw [Finset.prod_eq_one (fun j _=>H1 j),mul_one]

theorem jointPsiAugmentedSubstitution_good {n s d q:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)
    (ξ:Ambient n)(v:Fin s→Ambient n)(r:Fin s→ℝ)(u u':Fin q→Ambient n)
    (hExp:∀i,r i • v i=∑j∈I i,c j • w j)
    (hGood:∀j:Fin d,∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|)
    (hSign:∀j,actualComplexSign ⟪ξ,u j⟫_ℝ=actualComplexSign ⟪ξ,u' j⟫_ℝ):
    ((jointPsiSubstitutionOp Ψ I B hB w c).mul (actualDirectionalSignProduct u')).value ξ=
      (actualAugmentedPsiSymbol Ψ v u r).value ξ:=by
  change (jointPsiSubstitutionOp Ψ I B hB w c).value ξ*(actualDirectionalSignProduct u').value ξ=
    (actualJointPsiSymbol Ψ v r).value ξ*(actualDirectionalSignProduct u).value ξ
  rw [jointPsiSubstitutionOp_good Ψ hΨ I B hB w c ξ v r hExp hGood,
    actualDirectionalSignProduct_stable u u' ξ hSign]

end
end R604
