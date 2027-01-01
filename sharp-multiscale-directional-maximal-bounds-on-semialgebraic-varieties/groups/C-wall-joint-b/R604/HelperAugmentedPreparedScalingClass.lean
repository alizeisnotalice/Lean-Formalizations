module
public import R604.HelperAugmentedUniformPreparedClass
public import R604.HelperPsiReflectClass
public import R604.HelperAugmentedCurvePiece
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_uniform_prepared_augmented_scaled_class (m n s q L P0:ℕ)(hm:1≤m)
    (Q pL:ℕ[X])(CL:ℝ≥0∞)(hCL:CL≠⊤)
    (hInd:AugmentedGroupSquareClass m n (s*(n+1)) q m L P0 pL CL):
    ∃LL PP:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ LL M→
    ∀{D:ℕ}{α:Type*}[Fintype α](P:SamplingPreparedCell m (n+1) (s+q) D α)(hQ:P.K≤((Q.eval D:ℕ):ℝ))
      (hN:1≤Fintype.card α)(V:α→Fin (s+q)→Ambient (n+1))(c:α→Fin (s+q)→ℝ)
      (hV:∀z i,V z i=c z i • P.original z i)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^PP*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨LL,PP,p,C,hC,H⟩:=actual_uniform_prepared_augmented_class m n s q L P0 hm Q pL CL hCL hInd
  refine ⟨LL,PP,p,(Fintype.card (Fin s→Bool):ℝ≥0∞)*C,by finiteness,?_⟩
  intro Ψ M hM hΨ hMD D α _ P hQ hN V c hV f
  have hComp:=actual_augmentedPsi_scaled_le Ψ hΨ (Finset.univ:Finset α)
      (fun z i=>V z (Fin.castAdd q i)) (augmentedSmoothOriginal P) (fun z i=>V z (Fin.natAdd s i)) (augmentedSignOriginal P)
      (fun z i=>c z (Fin.castAdd q i)) (fun z i=>c z (Fin.natAdd s i))
      (fun z hz i=>hV z (Fin.castAdd q i)) (fun z hz i=>hV z (Fin.natAdd s i)) f
  apply (lintegral_mono_ae (hComp.mono (fun x hx=>(pow_le_pow_left' hx 2).trans (finite_iSup_square_le_sum _)))).trans
  rw [lintegral_finsetSum' _ (fun b _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).aemeasurable.pow_const 2)]
  apply (Finset.sum_le_sum (fun b _=>H (psiReflectPacket Ψ b hΨ) M hM (psiReflectPacket_unit Ψ b hΨ)
    (psiReflection_preserves_derivativeClass Ψ hΨ M hM hMD b) P hQ hN f)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

end
end R604
