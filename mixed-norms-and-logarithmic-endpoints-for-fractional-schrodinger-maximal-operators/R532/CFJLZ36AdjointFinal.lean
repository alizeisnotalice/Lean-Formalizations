module
public import R532.CFJLZ36AdjointOverlap

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- CFJLZ (3.14) with the actual original physical cutoff and adjoint,
for arbitrary finite index sets and integrable measurable test charge.
The only operator hypothesis is the original weak (2,2) maximal bound
at the lower regularity σ. No square-function estimate is assumed. -/
theorem actual_weakAdjointSquare {α s σ:ℝ}(hα:0<α)(hα1:α<1)(hσ:0<σ)(hss:σ≤ s)
    (hWeak:actualMixedWeakBound α σ 0 0 0 2 2 univ):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y,|T y|≤1)→
      ∀{g:ℝ→ℂ},Measurable g→Integrable g→∀I:Finset ℕ,
      (∑j∈I,∫⁻x,ENNReal.ofReal (‖annulusAdj α s σ ((2:ℝ)^j) T g x‖^2))≤
        ENNReal.ofReal C*(lorentzLayer (fun y=>‖g y‖))^(2:ℝ):=by
  obtain ⟨C,hC,hMain⟩:=adjointWeak2_frequency_square hα hσ hWeak
  let D:ℝ:=4*(2^(s-σ):ℝ)^2
  have hD:0<D:=by unfold D;positivity
  refine ⟨D*C,mul_pos hD hC,?_⟩
  intro T hT hTime g hg hI I
  let Z:=adjointFrequency α σ T g
  have hZ:Measurable Z:=(adjointFrequency_continuous hα σ hT hg hI).measurable
  have hMeas:∀j:ℕ,Measurable (fun η=>‖adjointAnnulusSpectrum α s σ ((2:ℝ)^j) T g η‖ₑ^(2:ℝ)):=
    fun j=>(truncatedAdjointSpectrum_continuous dyadicCutoff_smooth.continuous hα s σ ((2:ℝ)^j) hT hg hI).measurable.enorm.pow_const _
  have hS:∀j:ℕ,(∫⁻x,ENNReal.ofReal (‖annulusAdj α s σ ((2:ℝ)^j) T g x‖^2))=
      ∫⁻η,‖adjointAnnulusSpectrum α s σ ((2:ℝ)^j) T g η‖ₑ^(2:ℝ):=by
    intro j
    rw [←annulusAdj_square hα s σ (show 0<(2:ℝ)^j by positivity) hT hg hI]
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,←Real.rpow_two,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  simp_rw [hS]
  rw [←lintegral_finsetSum I (fun j _=>hMeas j)]
  calc
    _≤∫⁻η,ENNReal.ofReal D*‖Z η‖ₑ^(2:ℝ):=lintegral_mono (adjointAnnulus_pointwise_square hss α T g I)
    _=ENNReal.ofReal D*(∫⁻η,‖Z η‖ₑ^(2:ℝ)):=lintegral_const_mul _ (hZ.enorm.pow_const _)
    _≤ENNReal.ofReal D*(ENNReal.ofReal C*(lorentzLayer (fun y=>‖g y‖))^(2:ℝ)):=
      mul_le_mul_right (hMain hT hTime hg hI) _
    _=_:=by rw [ENNReal.ofReal_mul hD.le,mul_assoc]

end
end R532.CFJLZ36
