module
public import R604.HelperAugmentedDescent
public import R604.HelperAugmentedComparisonErrorClass
public import R604.ActualSamplingNormExpectation
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmentedComparison_descent_class (n s q d K:ℕ):
    ∃N L P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ L M→∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)
      (E:Finset α)(g:α→β)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E v u f x)^2∂volume)≤
        2*((2:ℝ≥0∞)^(2*K)*
          (∑I:Fin s→Finset (Fin d),∑p:Fin d→Bool,∑a∈E.image g,∫⁻x,
             (augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) (comparisonGroup g E a) F.w F.signAt f x)^2∂volume)+
          C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal F.B)^N*∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2):=by
  obtain ⟨N,L,P,C,hC,H⟩:=actualAugmentedComparisonFamily_error_square_class n s q d K
  refine ⟨N,L,P,C,hC,?_⟩
  intro Ψ M hM hBox hMD α β _ v u F hΨ E g f
  have hOrig:∀ᵐx:Ambient (n+1)∂volume,(augmentedPsiMaxRat Ψ E v u f x)^2≤
      2*((F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=by
    rw [←hΨ]
    exact (actualAugmentedComparisonFamily_original_le F E f).mono (fun _ hx=>(pow_le_pow_left' hx 2).trans (ennreal_add_sq_le _ _))
  apply (lintegral_mono_ae hOrig).trans
  have hSUM:Measurable (fun x=>(F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=
    ((F.maxRat_measurable E f).pow_const 2).add ((F.errMaxRat_measurable E f).pow_const 2)
  rw [lintegral_const_mul _ hSUM,lintegral_add_left ((F.maxRat_measurable E f).pow_const 2)]
  apply mul_le_mul' le_rfl (add_le_add _ (H Ψ M hM hBox hMD F hΨ E f))
  apply (actual_augmentedComparison_normalized_square F E f).trans
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum;intro I hI
  apply Finset.sum_le_sum;intro p hp
  let ψ:=normalizedTermPacket F.Ψ I F.B F.hB p
  apply (lintegral_mono (augmentedPsiMaxRat_partition_square ψ g E F.w F.signAt f)).trans_eq
  rw [lintegral_finsetSum _ (fun J _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2)]

end
end R604
