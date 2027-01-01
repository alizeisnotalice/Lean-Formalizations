module
public import R604.HelperAugmentedSamplingAE
public import R604.ActualSamplingNormExpectation
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem augmentedPsiMaxRat_partition_square {n s q:ℕ}{α β:Type*} [DecidableEq β]
    (Ψ:AmbientPacket s)(g:α→β) (E:Finset α) (v:α→Fin s→Ambient n) (u:α→Fin q→Ambient n)(f:AmbientL2 n) (x:Ambient n):
    (augmentedPsiMaxRat Ψ E v u f x)^2≤∑a∈E.image g,(augmentedPsiMaxRat Ψ (comparisonGroup g E a) v u f x)^2:=by
  unfold augmentedPsiMaxRat
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have ha:g z∈E.image g:=Finset.mem_image_of_mem g hz
  have hza:z∈comparisonGroup g E (g z):=Finset.mem_filter.mpr ⟨hz,rfl⟩
  let V:=fun a=> augmentedPsiMaxRat Ψ (comparisonGroup g E a) v u f x ^2
  apply LE.le.trans (b:=V (g z))
  · unfold V augmentedPsiMaxRat
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hza (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [V,augmentedPsiMaxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using Finset.single_le_sum (f:=V) (fun _ _=>zero_le) ha


theorem actual_augmentedComparison_descent (n s q d K:ℕ)(Ψ:AmbientPacket s):
    ∃N:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{α β:Type*}[DecidableEq β]{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d K α v u)(hΨ:F.Ψ=Ψ)
      (E:Finset α)(g:α→β)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E v u f x)^2∂volume)≤
        2*((2:ℝ≥0∞)^(2*K)*
          (∑I:Fin s→Finset (Fin d),∑p:Fin d→Bool,∑a∈E.image g,∫⁻x,
             (augmentedPsiMaxRat (normalizedTermPacket F.Ψ I F.B F.hB p) (comparisonGroup g E a) F.w F.signAt f x)^2∂volume)+
          C*(ENNReal.ofReal F.B)^N*∑z∈E,ENNReal.ofReal ‖F.proj z f‖^2):=by
  obtain ⟨N,C,hC,H⟩:=actualAugmentedComparisonFamily_error_square n s q d K Ψ
  refine ⟨N,C,hC,?_⟩
  intro α β _ v u F hΨ E g f
  have hOrig:∀ᵐx:Ambient (n+1)∂volume,(augmentedPsiMaxRat Ψ E v u f x)^2≤
      2*((F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=by
    rw [←hΨ]
    exact (actualAugmentedComparisonFamily_original_le F E f).mono (fun _ hx=>(pow_le_pow_left' hx 2).trans (ennreal_add_sq_le _ _))
  apply (lintegral_mono_ae hOrig).trans
  have hSUM:Measurable (fun x=>(F.maxRat E f x)^2+(F.errMaxRat E f x)^2):=
    ((F.maxRat_measurable E f).pow_const 2).add ((F.errMaxRat_measurable E f).pow_const 2)
  rw [lintegral_const_mul _ hSUM,lintegral_add_left ((F.maxRat_measurable E f).pow_const 2)]
  apply mul_le_mul' le_rfl (add_le_add _ (H F hΨ E f))
  apply (actual_augmentedComparison_normalized_square F E f).trans
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum;intro I hI
  apply Finset.sum_le_sum;intro p hp
  let ψ:=normalizedTermPacket F.Ψ I F.B F.hB p
  apply (lintegral_mono (augmentedPsiMaxRat_partition_square ψ g E F.w F.signAt f)).trans_eq
  rw [lintegral_finsetSum _ (fun J _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).pow_const 2)]

end
end R604
