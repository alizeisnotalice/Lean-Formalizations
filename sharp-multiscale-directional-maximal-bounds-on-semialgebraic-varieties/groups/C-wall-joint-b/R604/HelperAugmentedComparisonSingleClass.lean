module
public import R604.HelperAugmentedComparisonSingle
public import R604.HelperJointPsiUniformSum
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmentedComparison_single_class (n s q d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)
      (z:α)(r:Fin s→ℚ)(f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖≤
       ENNReal.ofReal (C*(M+1)^(d+1)*F.B^N)*groupMaximal ({()}:Finset Unit) (fun _=>F.w z)
          (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) f) x:=by
  obtain ⟨N,C,hC,H⟩:=actual_jointPsiAlternative_upper_class n s d K
  refine ⟨N,C,hC,?_⟩
  intro Ψ M hM hMD α v u F hΨ z r f
  unfold ActualAugmentedComparisonFamily.op
  rw [actualBoundedMultiplier_mul_comp,hΨ]
  exact H Ψ M hM hMD (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r) (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) f)

end
end R604
