module
public import R604.HelperJointPsiUniformTerm

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_jointPsiAlternative_upper_class (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→∀(I:Fin K→Fin s→Finset (Fin d)) (J:Fin d→Fin K)
      (B:ℝ)(hB:1≤B)(w:Fin d→Ambient (n+1))(c:Fin d→ℝ)(f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume, ENNReal.ofReal ‖actualBoundedMultiplier (jointPsiAlternativeOp Ψ I J B hB w c) f x‖≤
         ENNReal.ofReal (C*(M+1)^(d+1)*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
  obtain ⟨N,C,hC,H⟩:=actual_jointPsiAlternative_term_upper_class n s d K
  refine ⟨N,(2:ℝ)^K*C,by positivity,fun Ψ M hM hΨ I J B hB w c f=>?_⟩
  let L0:=fun S=>actualBoundedMultiplier (jointPsiAlternativeTerm Ψ I J S B hB w c) f
  let a:=fun S:Finset (Fin K)=>-((-1:ℂ)^S.card)
  have heq:actualBoundedMultiplier (jointPsiAlternativeOp Ψ I J B hB w c) f=∑S∈alternativeTermFamily K,a S • L0 S:=
    boundedSymbolSum_actual _ _ _ _
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀S∈alternativeTermFamily K,
      ENNReal.ofReal ‖L0 S x‖≤ENNReal.ofReal (C*(M+1)^(d+1)*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=
    (ae_ball_iff (alternativeTermFamily K).finite_toSet.countable).mpr (fun S _=>H Ψ M hM hΨ I J S B hB w c f)
  filter_upwards [ambientLp_coe_sum_smul (alternativeTermFamily K) a L0,hAll] with x hx hAll
  rw [heq,hx]
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hTerm:∀S∈alternativeTermFamily K,
      ENNReal.ofReal ‖a S*L0 S x‖≤ENNReal.ofReal (C*(M+1)^(d+1)*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
    intro S hS
    unfold a
    rw [norm_mul,norm_neg,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact hAll S hS
  apply (Finset.sum_le_sum hTerm).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _≤(2:ℝ≥0∞)^K*(ENNReal.ofReal (C*(M+1)^(d+1)*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x):=by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast alternativeTermFamily_card K
    _=_:=by
      rw [←mul_assoc]
      congr 1
      calc
        _=ENNReal.ofReal ((2:ℝ)^K*(C*(M+1)^(d+1)*B^N)):=by
          simp only [ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^K),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
        _=_:=by congr 1;ring

end
end R604
