module
public import R604.ActualComparisonTelescope
public import R604.HelperAugmentedConflictMax

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem augmented_comparison_telescope_pointwise {n s q d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ℕ→ActualAugmentedComparisonFamily n s q d K α v u)(Ψ:AmbientPacket s)(J:ℕ)(hΨ:(F J).Ψ=Ψ)(E:Finset α)(f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,augmentedPsiMaxRat Ψ E v u f x≤
      (F 0).maxRat E f x+
      (∑j∈Finset.range J,augmentedComparisonDifferenceMax (F j) (F (j+1)) E f x)+
      (F J).errMaxRat E f x:=by
  have hTel:∀z r,actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f=
    actualBoundedMultiplier ((F 0).op z r) f+
      (∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f)+(F J).err z r f:=by
    intro z r
    unfold augmentedComparisonDifference ActualAugmentedComparisonFamily.err
    rw [Finset.sum_range_sub (fun j=>actualBoundedMultiplier ((F j).op z r) f) J]
    rw [hΨ]
    abel
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,
      actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x=
        actualBoundedMultiplier ((F 0).op z r) f x+
          (∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f x)+(F J).err z r f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    apply ae_all_iff.mpr
    intro r
    rw [hTel z r]
    filter_upwards [Lp.coeFn_add
        (actualBoundedMultiplier ((F 0).op z r) f+∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f)
        ((F J).err z r f),
      Lp.coeFn_add (actualBoundedMultiplier ((F 0).op z r) f)
        (∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f),
      Lp.coeFn_finsetSum (Finset.range J) (fun j=>augmentedComparisonDifference (F j) (F (j+1)) z r f)] with x h h1 h2
    simp only [Pi.add_apply] at h h1
    rw [h,h1,h2,Finset.sum_apply]
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  rw [hx z hz r]
  have H₀:ENNReal.ofReal ‖actualBoundedMultiplier ((F 0).op z r) f x‖≤(F 0).maxRat E f x:=by
    unfold ActualAugmentedComparisonFamily.maxRat
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have HJ:ENNReal.ofReal ‖(F J).err z r f x‖≤(F J).errMaxRat E f x:=by
    unfold ActualAugmentedComparisonFamily.errMaxRat
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have HD:ENNReal.ofReal ‖∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f x‖≤
        ∑j∈Finset.range J,augmentedComparisonDifferenceMax (F j) (F (j+1)) E f x:=by
    apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    apply Finset.sum_le_sum
    intro j hj
    unfold augmentedComparisonDifferenceMax
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply add_le_add _ HJ
  have H':=ENNReal.ofReal_le_ofReal (norm_add_le
    (actualBoundedMultiplier ((F 0).op z r) f x)
    (∑j∈Finset.range J,augmentedComparisonDifference (F j) (F (j+1)) z r f x))
  apply H'.trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add H₀ HD

end
end R604
