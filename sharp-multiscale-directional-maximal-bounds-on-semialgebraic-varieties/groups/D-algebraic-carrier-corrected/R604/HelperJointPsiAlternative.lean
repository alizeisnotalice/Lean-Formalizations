module
public import R604.HelperJointPsiSubstitution

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def jointPsiAlternativeTerm {n s d K:ℕ}(Ψ:AmbientPacket s)(I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K)(S:Finset (Fin K))(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ):BoundedFrequencySymbol n:=
  jointPsiSubstitutionOp Ψ (alternativeTermList I S) B hB w (alternativeTermCoeff J S c)

def jointPsiAlternativeOp {n s d K:ℕ}(Ψ:AmbientPacket s)(I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ):BoundedFrequencySymbol n:=
  boundedSymbolSum (alternativeTermFamily K) (fun S=>-((-1:ℂ)^S.card))
    (fun S=>jointPsiAlternativeTerm Ψ I J S B hB w c)

theorem jointPsiAlternativeTerm_value {n s d K:ℕ}(Ψ:AmbientPacket s)(I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K)(S:Finset (Fin K))(B:ℝ)(hB:1≤B)(hS:S.Nonempty)
    (w:Fin d→Ambient n)(c:Fin d→ℝ)(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)(hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j):
    (jointPsiAlternativeTerm Ψ I J S B hB w c).value ξ=
      (actualJointPsiSymbol Ψ v r).value ξ*∏σ∈S,alternativeExtraProduct J B w c σ ξ:=by
  obtain ⟨σ,hσ,hSelect⟩:=selectedAlternative_some hS
  rw [jointPsiAlternativeTerm,jointPsiSubstitutionOp_value,alternativeCoeff_extra_product]
  have hI:alternativeTermList I S=I σ:=by funext i;simp [alternativeTermList,hSelect]
  rw [hI]
  have H:∀i,(∑j∈I σ i,alternativeTermCoeff J S c j*⟪ξ,w j⟫_ℝ)=r i*⟪ξ,v i⟫_ℝ:=by
    intro i
    have h:=congrArg (fun y:Ambient n=>⟪ξ,y⟫_ℝ) (hExp σ i)
    rw [inner_smul_right,inner_sum] at h
    simp only [inner_smul_right,RCLike.conj_to_real] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    simp [alternativeTermCoeff,hPart σ i j hj,hσ]
  have hEq:WithLp.toLp 2 (fun i=>∑j∈I σ i,alternativeTermCoeff J S c j*⟪ξ,w j⟫_ℝ)=actualPsiArguments v r ξ:=by
    ext i
    rw [actualPsiArguments_coord]
    exact H i
  rw [hEq]
  rfl

theorem jointPsiAlternativeOp_value {n s d K:ℕ}(Ψ:AmbientPacket s)(I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)(hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j):
    (jointPsiAlternativeOp Ψ I J B hB w c).value ξ=
      (actualJointPsiSymbol Ψ v r).value ξ*(1-∏σ:Fin K,(1-alternativeExtraProduct J B w c σ ξ)):=by
  rw [alternative_product_expansion,Finset.mul_sum]
  unfold jointPsiAlternativeOp
  change (∑S∈alternativeTermFamily K,-((-1:ℂ)^S.card)*(jointPsiAlternativeTerm Ψ I J S B hB w c).value ξ)=_
  apply Finset.sum_congr rfl
  intro S hS
  rw [jointPsiAlternativeTerm_value Ψ I J S B hB (alternativeTermFamily_nonempty hS) w c v r ξ hPart hExp]
  ring

theorem jointPsiAlternativeOp_good {n s d K:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (I:Fin K→Fin s→Finset (Fin d))(J:Fin d→Fin K)(B:ℝ)(hB:1≤B)
    (w:Fin d→Ambient n)(c:Fin d→ℝ)(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)(hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j)
    (hGood:∃σ:Fin K,∀j:Fin d,J j=σ→∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|):
    (jointPsiAlternativeOp Ψ I J B hB w c).value ξ=(actualJointPsiSymbol Ψ v r).value ξ:=by
  rw [jointPsiAlternativeOp_value Ψ I J B hB w c v r ξ hPart hExp]
  by_cases hz:(actualJointPsiSymbol Ψ v r).value ξ=0
  · rw [hz,zero_mul]
  · have hNZ:∀i,|r i*⟪ξ,v i⟫_ℝ|≤1:=by
      have h:=hΨ (actualPsiArguments v r ξ) hz
      simpa only [actualPsiArguments_coord] using h
    obtain ⟨σ,hσ⟩:=hGood
    have H:alternativeExtraProduct J B w c σ ξ=1:=by
      unfold alternativeExtraProduct
      apply Finset.prod_eq_one
      intro j hj
      obtain ⟨i,hi⟩:=hσ j (Finset.mem_filter.mp hj).2
      apply smoothExtraCutoff_one
      have hp:0<B:=by linarith
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      calc
        _≤B⁻¹*(B*|r i*⟪ξ,v i⟫_ℝ|):=mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
        _=|r i*⟪ξ,v i⟫_ℝ|:=by field_simp
        _≤1:=hNZ i
    rw [Finset.prod_eq_zero (Finset.mem_univ σ) (by rw [H,sub_self]),sub_zero,mul_one]

theorem augmentedPsiAlternative_good_projection {n s d K q:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (I:Fin K→Fin s→Finset (Fin d))(J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)
    (v:Fin s→Ambient n)(r:Fin s→ℝ)(u u':Fin q→Ambient n)(S:Set (Ambient n))(hS:MeasurableSet S)
    (hPart:∀σ i j,j∈I σ i→J j=σ)(hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j)
    (hGood:∀ᵐξ:Ambient n∂volume,ξ∉S→∃σ:Fin K,∀j:Fin d,J j=σ→∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|)
    (hSign:∀ᵐξ:Ambient n∂volume,ξ∉S→∀i,actualComplexSign ⟪ξ,u i⟫_ℝ=actualComplexSign ⟪ξ,u' i⟫_ℝ)
    (f:AmbientL2 n):
    let m:=actualAugmentedPsiSymbol Ψ v u r
    let l:=(jointPsiAlternativeOp Ψ I J B hB w c).mul (actualDirectionalSignProduct u')
    actualBoundedMultiplier m f=actualBoundedMultiplier l f+
      actualBoundedMultiplier m (actualFrequencyProjection n S hS f)-actualBoundedMultiplier l (actualFrequencyProjection n S hS f):=by
  apply actual_multiplier_good_identity
  filter_upwards [hGood,hSign] with ξ hg hs hξ
  change (actualJointPsiSymbol Ψ v r).value ξ*(actualDirectionalSignProduct u).value ξ=
    (jointPsiAlternativeOp Ψ I J B hB w c).value ξ*(actualDirectionalSignProduct u').value ξ
  rw [jointPsiAlternativeOp_good Ψ hΨ I J B hB w c v r ξ hPart hExp (hg hξ),
    actualDirectionalSignProduct_stable u u' ξ (hs hξ)]

end
end R604
