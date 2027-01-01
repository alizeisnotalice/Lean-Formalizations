module
public import R604.HelperAugmentedComparisonFamily
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem augmentedPsi_fixed_radius_pointwise {n s q:ℕ}(Ψ:AmbientPacket s)
    (v:Fin s→Ambient (n+1))(u:Fin q→Ambient (n+1))(r:Fin s→ℝ)(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,
      ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ v u r) f x‖≤
        jointPsiKernelBound Ψ*groupMaximal ({()}:Finset Unit) (fun _=>v) (actualBoundedMultiplier (actualDirectionalSignProduct u) f) x:=by
  let g:=actualBoundedMultiplier (actualDirectionalSignProduct u) f
  let w:=fun i=>r i • v i
  have hScale:=actual_group_labels_scaled_le ({()}:Finset Unit) (fun _=>w) (fun _=>v) (fun _=>r)
    (fun z hz i=>rfl) g
  filter_upwards [actualAugmentedPsi_physical Ψ v u r f,
    formalKernel_l2_integrable_bound w (𝓕⁻ Ψ) g,hScale] with x hx hK hScale
  rw [hx]
  exact hK.2.trans (mul_le_mul' le_rfl hScale)

theorem actual_augmentedComparison_single (n s q d K:ℕ)(Ψ:AmbientPacket s):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)
      (z:α)(r:Fin s→ℚ)(f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖≤
       ENNReal.ofReal (C*F.B^N)*groupMaximal ({()}:Finset Unit) (fun _=>F.w z)
          (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) f) x:=by
  obtain ⟨N,C,hC,H⟩:=actual_jointPsiAlternative_upper n s d K Ψ
  refine ⟨N,C,hC,?_⟩
  intro α v u F hΨ z r f
  unfold ActualAugmentedComparisonFamily.op
  rw [actualBoundedMultiplier_mul_comp,hΨ]
  exact H (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r) (actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) f)

end
end R604
