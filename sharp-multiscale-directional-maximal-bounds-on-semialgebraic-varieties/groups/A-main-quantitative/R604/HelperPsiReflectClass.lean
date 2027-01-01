module
public import R604.HelperAugmentedCurveLabelsClass
@[expose] public section
namespace R604
open Set MeasureTheory Metric FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem psiReflection_preserves_derivativeClass {s N:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (M:ℝ)(hM:0≤M)(hD:jointPsiDerivativeClass Ψ N M)(p:Fin s→Bool):
    jointPsiDerivativeClass (psiReflectPacket Ψ p hΨ) N M:=by
  intro j hj y
  let L:=psiReflection p
  have hEq:(psiReflectPacket Ψ p hΨ:Ambient s→ℂ)=Function.comp (Ψ:Ambient s→ℂ) L:=by funext x;rfl
  rw [hEq,L.iteratedFDeriv_comp_right (Ψ.smooth ⊤) y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖psiReflection p x‖≤_
    rw [psiReflection_norm,one_mul]
  have hP:‖L‖^j≤1:=by simpa using pow_le_pow_left₀ (norm_nonneg _) hL j
  exact (mul_le_mul (hD j hj _) hP (by positivity) hM).trans_eq (mul_one _)

end
end R604
