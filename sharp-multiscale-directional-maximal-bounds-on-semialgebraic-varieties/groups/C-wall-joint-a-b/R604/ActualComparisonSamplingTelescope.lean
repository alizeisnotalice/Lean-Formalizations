module
public import R604.ActualConflictPartitionEnergy

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem comparison_telescope_spatial {n s d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ℕ→ActualComparisonFamily n s d K α v)(J:ℕ)(E:Finset α)(f:AmbientL2 n):
    ennL2Size volume (smoothGroupMaxRat E v f)≤
      ennL2Size volume ((F 0).maxRat E f)+
      (∑j∈Finset.range J,ennL2Size volume (comparisonDifferenceMax (F j) (F (j+1)) E f))+
      ennL2Size volume ((F J).errMaxRat E f):=by
  let D:=fun j=>comparisonDifferenceMax (F j) (F (j+1)) E f
  have hD:∀j,AEMeasurable (D j) volume:=fun j=>(comparisonDifferenceMax_measurable _ _ _ _).aemeasurable
  have hS:AEMeasurable (fun x=>∑j∈Finset.range J,D j x) volume:=by
    have H:=Finset.aemeasurable_sum (Finset.range J) (fun j _=>hD j)
    convert H using 1
    funext x
    rw [Finset.sum_apply]
  have hI:=((F 0).maxRat_measurable E f).aemeasurable (μ:=volume)
  have hT:=((F J).errMaxRat_measurable E f).aemeasurable (μ:=volume)
  apply (ennL2Size_mono_ae (comparison_telescope_pointwise F J E f)).trans
  apply (ennL2Size_add volume (hI.add hS) hT).trans
  exact add_le_add ( (ennL2Size_add volume hI hS).trans
    (add_le_add le_rfl (ennL2Size_sum volume _ D fun j _=>hD j))) le_rfl

theorem ennL2Size_const_prob {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (c:ℝ≥0∞):ennL2Size μ (fun _=>c)=c:=by
  unfold ennL2Size
  rw [lintegral_const,measure_univ,mul_one,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

theorem ennL2Size_rpow_half {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(Q:Ω→ℝ≥0∞):
    ennL2Size μ (fun ω=>(Q ω)^(1/2:ℝ))=(∫⁻ω,Q ω∂μ)^(1/2:ℝ):=by
  unfold ennL2Size
  congr 1
  apply lintegral_congr
  intro ω
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]

/-- Sample averaging can be performed on the explicit scalar
majorants. It does not require a jointly measurable choice of
representatives of the sample-dependent L² equivalence classes. -/
theorem actual_comparison_sampling_telescope {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {n s d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:Ω→ℕ→ActualComparisonFamily n s d K α v)(J:ℕ)(E:Finset α)(f:AmbientL2 n)
    (I T:Ω→ℝ≥0∞)(D:ℕ→Ω→ℝ≥0∞)
    (hI:AEMeasurable I μ)(hT:AEMeasurable T μ)(hD:∀j<J,AEMeasurable (D j) μ)
    (hInit:∀ᵐω∂μ,∫⁻x,((F ω 0).maxRat E f x)^2∂volume≤I ω)
    (hLast:∀ᵐω∂μ,∫⁻x,((F ω J).errMaxRat E f x)^2∂volume≤T ω)
    (hDiff:∀ᵐω∂μ,∀j<J,∫⁻x,(comparisonDifferenceMax (F ω j) (F ω (j+1)) E f x)^2∂volume≤D j ω):
    ennL2Size volume (smoothGroupMaxRat E v f)≤
      (∫⁻ω,I ω∂μ)^(1/2:ℝ)+(∑j∈Finset.range J,(∫⁻ω,D j ω∂μ)^(1/2:ℝ))+
      (∫⁻ω,T ω∂μ)^(1/2:ℝ):=by
  let A:=fun ω=>(I ω)^(1/2:ℝ)
  let B:=fun j ω=>(D j ω)^(1/2:ℝ)
  let C:=fun ω=>(T ω)^(1/2:ℝ)
  have hA:AEMeasurable A μ:=hI.pow_const _
  have hB:∀j∈Finset.range J,AEMeasurable (B j) μ:=fun j hj=>(hD j (Finset.mem_range.mp hj)).pow_const _
  have hC:AEMeasurable C μ:=hT.pow_const _
  have hS:AEMeasurable (fun ω=>∑j∈Finset.range J,B j ω) μ:=by
    have H:=Finset.aemeasurable_sum (Finset.range J) hB
    convert H using 1
    funext ω
    rw [Finset.sum_apply]
  have hPt:∀ᵐω∂μ,ennL2Size volume (smoothGroupMaxRat E v f)≤A ω+(∑j∈Finset.range J,B j ω)+C ω:=by
    filter_upwards [hInit,hLast,hDiff] with ω h₀ hJ hMid
    apply (comparison_telescope_spatial (F ω) J E f).trans
    exact add_le_add (add_le_add (ennL2Size_le_of_square volume h₀)
      (Finset.sum_le_sum fun j hj=>ennL2Size_le_of_square volume (hMid j (Finset.mem_range.mp hj))))
      (ennL2Size_le_of_square volume hJ)
  have H:=ennL2Size_mono_ae (μ:=μ) hPt
  rw [ennL2Size_const_prob] at H
  apply H.trans
  apply (ennL2Size_add μ (hA.add hS) hC).trans
  apply (add_le_add ((ennL2Size_add μ hA hS).trans (add_le_add le_rfl
      (ennL2Size_sum μ _ B hB))) le_rfl).trans_eq
  unfold A B C
  simp_rw [ennL2Size_rpow_half]

end
end R604
