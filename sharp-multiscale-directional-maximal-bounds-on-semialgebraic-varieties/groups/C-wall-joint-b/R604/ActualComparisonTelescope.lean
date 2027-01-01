module
public import R604.PublicPaperVocabulary
public import R604.ActualConflictExpectedGroup

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: ennL2Size

theorem ennL2Size_mono_ae {X:Type*}[MeasurableSpace X]{μ:Measure X}{f g:X→ℝ≥0∞}
    (h:f≤ᵐ[μ]g):ennL2Size μ f≤ennL2Size μ g:=by
  unfold ennL2Size
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono (fun _ h=>pow_le_pow_left' h 2))) (by norm_num)

theorem ennL2Size_add {X:Type*}[MeasurableSpace X](μ:Measure X){f g:X→ℝ≥0∞}
    (hf:AEMeasurable f μ)(hg:AEMeasurable g μ):
    ennL2Size μ (fun x=>f x+g x)≤ennL2Size μ f+ennL2Size μ g:=by
  unfold ennL2Size
  exact_mod_cast ENNReal.lintegral_Lp_add_le hf hg (by norm_num:1≤(2:ℝ))

theorem ennL2Size_sum {X ι:Type*}[MeasurableSpace X](μ:Measure X)(E:Finset ι)
    (f:ι→X→ℝ≥0∞)(hf:∀i∈E,AEMeasurable (f i) μ):
    ennL2Size μ (fun x=>∑i∈E,f i x)≤∑i∈E,ennL2Size μ (f i):=by
  classical
  induction E using Finset.induction_on with
  | empty=>simp [ennL2Size]
  | insert i E hi ih =>
    simp only [Finset.sum_insert hi]
    have hS:AEMeasurable (fun x=>∑i∈E,f i x) μ:=by
      have H:AEMeasurable (∑i∈E,f i) μ:=Finset.aemeasurable_sum _ (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
      convert H using 1
      funext x
      rw [Finset.sum_apply]
    exact (ennL2Size_add μ (hf i (Finset.mem_insert_self _ _)) hS).trans
      (add_le_add le_rfl (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))))

theorem ennL2Size_le_of_square {X:Type*}[MeasurableSpace X](μ:Measure X){f:X→ℝ≥0∞}{C:ℝ≥0∞}
    (h:(∫⁻x,(f x)^2∂μ)≤C):ennL2Size μ f≤C^(1/2:ℝ):=
  ENNReal.rpow_le_rpow h (by norm_num)

/-- Exact finite operator telescope; the same original label and
radius survive through every level, no interchange of infinite
maxima is involved. -/
theorem comparison_telescope_pointwise {n s d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ℕ→ActualComparisonFamily n s d K α v)(J:ℕ)(E:Finset α)(f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,smoothGroupMaxRat E v f x≤
      (F 0).maxRat E f x+
      (∑j∈Finset.range J,comparisonDifferenceMax (F j) (F (j+1)) E f x)+
      (F J).errMaxRat E f x:=by
  have hTel:∀z r,actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f=
    actualBoundedMultiplier ((F 0).op z r) f+
      (∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f)+(F J).err z r f:=by
    intro z r
    unfold comparisonDifference ActualComparisonFamily.err
    rw [Finset.sum_range_sub (fun j=>actualBoundedMultiplier ((F j).op z r) f) J]
    abel
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,
      actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x=
        actualBoundedMultiplier ((F 0).op z r) f x+
          (∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f x)+(F J).err z r f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro z hz
    apply ae_all_iff.mpr
    intro r
    rw [hTel z r]
    filter_upwards [Lp.coeFn_add
        (actualBoundedMultiplier ((F 0).op z r) f+∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f)
        ((F J).err z r f),
      Lp.coeFn_add (actualBoundedMultiplier ((F 0).op z r) f)
        (∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f),
      Lp.coeFn_finsetSum (Finset.range J) (fun j=>comparisonDifference (F j) (F (j+1)) z r f)] with x h h1 h2
    simp only [Pi.add_apply] at h h1
    rw [h,h1,h2,Finset.sum_apply]
  filter_upwards [hAll] with x hx
  unfold smoothGroupMaxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  rw [hx z hz r]
  have H₀:ENNReal.ofReal ‖actualBoundedMultiplier ((F 0).op z r) f x‖≤(F 0).maxRat E f x:=by
    unfold ActualComparisonFamily.maxRat
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have HJ:ENNReal.ofReal ‖(F J).err z r f x‖≤(F J).errMaxRat E f x:=by
    unfold ActualComparisonFamily.errMaxRat
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  have HD:ENNReal.ofReal ‖∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f x‖≤
        ∑j∈Finset.range J,comparisonDifferenceMax (F j) (F (j+1)) E f x:=by
    apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    apply Finset.sum_le_sum
    intro j hj
    unfold comparisonDifferenceMax
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply add_le_add _ HJ
  have H':=ENNReal.ofReal_le_ofReal (norm_add_le
    (actualBoundedMultiplier ((F 0).op z r) f x)
    (∑j∈Finset.range J,comparisonDifference (F j) (F (j+1)) z r f x))
  apply H'.trans
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add H₀ HD

end
end R604
