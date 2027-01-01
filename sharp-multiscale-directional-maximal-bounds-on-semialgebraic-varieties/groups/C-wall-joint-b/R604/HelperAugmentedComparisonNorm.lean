module
public import R604.HelperJointPsiNormalizedTerm
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmentedComparison_normalized_pointwise {n s q d K:ℕ}{α:Type*}
    {v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
    (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(E:Finset α)(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,F.maxRat E f x≤(2:ℝ≥0∞)^K*
      (⨆I:Fin s→Finset (Fin d),⨆p:Fin d→Bool,augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f x):=by
  let M:=fun x:Ambient (n+1)=>⨆I:Fin s→Finset (Fin d),⨆p:Fin d→Bool,
    augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f x
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
      ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖≤(2:ℝ≥0∞)^K*M x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr;intro z hz
    apply ae_all_iff.mpr;intro r
    let g:=actualBoundedMultiplier (actualDirectionalSignProduct (F.signAt z)) f
    let T:=fun S=>actualBoundedMultiplier (jointPsiAlternativeTerm F.Ψ (F.I z) (F.J z) S F.B F.hB (F.w z) (F.coeff z r)) g
    let a:=fun S:Finset (Fin K)=>-((-1:ℂ)^S.card)
    have heq:actualBoundedMultiplier (F.op z r) f=∑S∈alternativeTermFamily K,a S • T S:=by
      unfold ActualAugmentedComparisonFamily.op
      rw [actualBoundedMultiplier_mul_comp]
      exact boundedSymbolSum_actual _ _ _ _
    have hEach:∀ᵐx:Ambient (n+1)∂volume,∀S∈alternativeTermFamily K,ENNReal.ofReal ‖T S x‖≤M x:=by
      apply (ae_ball_iff (alternativeTermFamily K).finite_toSet.countable).mpr
      intro S hS
      let I:=alternativeTermList (F.I z) S
      let c:=alternativeTermCoeff (F.J z) S (F.coeff z r)
      have hEq:T S=actualBoundedMultiplier ((jointPsiSubstitutionOp F.Ψ I F.B F.hB (F.w z) c).mul (actualDirectionalSignProduct (F.signAt z))) f:=by
        rw [actualBoundedMultiplier_mul_comp];rfl
      rw [hEq]
      filter_upwards [actual_augmented_substitution_normalized_le F.Ψ E F.w F.signAt I F.B F.hB z hz c f] with x hx
      exact hx.trans (le_iSup (fun I=>⨆p:Fin d→Bool,augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f x) I)
    filter_upwards [ambientLp_coe_sum_smul (alternativeTermFamily K) a T,hEach] with x hx hEach
    rw [heq,hx]
    apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    have hTerm:∀S∈alternativeTermFamily K,ENNReal.ofReal ‖a S*T S x‖≤M x:=by
      intro S hS
      unfold a
      rw [norm_mul,norm_neg,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact hEach S hS
    apply (Finset.sum_le_sum hTerm).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    exact_mod_cast alternativeTermFamily_card K
  filter_upwards [hAll] with x hx
  unfold ActualAugmentedComparisonFamily.maxRat
  exact iSup_le (fun z=>iSup_le (fun hz=>iSup_le (fun r=>iSup_le (fun _=>hx z hz r))))

theorem actual_augmentedComparison_normalized_square {n s q d K:ℕ}{α:Type*}
    {v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
    (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(E:Finset α)(f:AmbientL2 (n+1)):
    (∫⁻x,(F.maxRat E f x)^2∂volume)≤(2:ℝ≥0∞)^(2*K)*
       ∑I:Fin s→Finset (Fin d),∑p:Fin d→Bool,∫⁻x,
       (augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f x)^2∂volume:=by
  classical
  let G:=fun (I:Fin s→Finset (Fin d))(p:Fin d→Bool)=>augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) E F.w F.signAt f
  have hPt:∀ᵐx:Ambient (n+1)∂volume,(F.maxRat E f x)^2≤(2:ℝ≥0∞)^(2*K)*∑I,∑p,(G I p x)^2:=by
    filter_upwards [actual_augmentedComparison_normalized_pointwise F E f] with x hx
    apply (pow_le_pow_left' hx 2).trans
    rw [mul_pow,←pow_mul,Nat.mul_comm K 2]
    apply mul_le_mul' le_rfl
    apply (finite_iSup_square_le_sum (fun I=>⨆p,G I p x)).trans
    exact Finset.sum_le_sum (fun I _=>finite_iSup_square_le_sum (fun p=>G I p x))
  apply (lintegral_mono_ae hPt).trans_eq
  have hM:Measurable (fun x=>∑I,∑p,(G I p x)^2):=
    Finset.measurable_sum _ (fun I _=>Finset.measurable_sum _ (fun p _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2))
  rw [lintegral_const_mul _ hM,lintegral_finsetSum _ (fun I _=>Finset.measurable_sum _ (fun p _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2))]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [lintegral_finsetSum _ (fun p _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2)]

end
end R604
