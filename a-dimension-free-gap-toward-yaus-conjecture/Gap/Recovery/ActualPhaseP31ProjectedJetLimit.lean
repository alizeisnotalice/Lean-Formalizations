module
public import Gap.Recovery.ActualPhaseP31WeakTensorLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem actual_projected_source_coordinate_memLp {ρ w : Amb n→ℝ} {A : Amb n→End n}
    (pair : SmoothPair ρ A) (hw : MemLp w 2 (round n)) :
    MemLp (fun x=>Geometry.tensorCoordinates (stressSource ρ A w x)) 2 (round n) := by
  let T x := ρ x • skewStressColumn A x
  have hT : Continuous T := pair.1.continuous.smul (skewStressColumn_continuous pair.2.1.continuous)
  apply (phase_memLp_fiber hw hT).ae_eq
  apply ae_of_all
  intro x
  change (ρ x • skewStressColumn A x) (w x)=Geometry.tensorCoordinates ((ρ x*w x) • A x)
  rw [map_smul]
  change ρ x • (w x • Geometry.tensorCoordinates (A x))=_
  rw [smul_smul]

theorem actual_projected_weak_green (hn : 0<n) {l : ℝ} (hl : 0<l)
    {ρ w : Amb n→ℝ} {A : Amb n→End n} {dw : Amb n→Amb n}
    (pair : SmoothPair ρ A) (hwm : Measurable w) (hdwm : Measurable dw)
    (hw : VolumeHOne w dw)
    (u : RoundDomain n) {B : ℝ} (hB : 0≤B)
    (hu : ∀ᵐ x∂round n,|roundH2Value u x|≤B) :
    let P:=tensorRotationHeat hn l.toNNReal (stressSource ρ A w)
    let D:=vectorRotationHeat hn l.toNNReal (fun x=>ρ x • A x (dw x))
    (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
      -(∫ x,roundH2Value u x*⟪D x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫ x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n := by
  let μ:=round n
  let S x:=ρ x • skewStressColumn A x
  let C x:=ρ x • A x
  have hS : Continuous S := pair.1.continuous.smul (skewStressColumn_continuous pair.2.1.continuous)
  have hC : Continuous C := pair.1.continuous.smul pair.2.1.continuous
  let V := stressSource ρ A w
  let Y x:=C x (dw x)
  have hVm : Measurable V := (pair.1.continuous.measurable.mul hwm).smul pair.2.1.continuous.measurable
  have hYm : Measurable Y := (continuous_fst.clm_apply continuous_snd).measurable.comp (hC.measurable.prodMk hdwm)
  have hVL := actual_projected_source_coordinate_memLp pair hw.1
  have hYL := phase_memLp_fiber hw.2.1 hC
  obtain ⟨hW,hDW,f,hf,hfLim,hdfLim⟩ := hw
  let T j := stressSource ρ A (f j)
  let K j x := C x (gradS (f j) x)
  have hTs j : IsRoundSymmetricTensor (T j) :=
    (smoothPair_roundTensor pair).smul (pair.1.mul (hf j))
  have hTm j := (hTs j).smooth.continuous.measurable
  have hKm j := (hC.clm_apply (contDiff_gradS (hf j)).continuous).measurable
  have hF j : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
  have hdF j : MemLp (gradS (f j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
  have hTL j := actual_projected_source_coordinate_memLp pair (hF j)
  have hKL j := phase_memLp_fiber (hdF j) hC
  have hU := tendsto_toLp_of_norm_sq_difference hF hW
    (show Tendsto (fun j=>∫ x,‖f j x-w x‖^2∂μ) atTop (𝓝 0) from by
      simpa only [Real.norm_eq_abs,sq_abs] using hfLim)
  have hD := tendsto_toLp_of_norm_sq_difference hdF hDW hdfLim
  have hS' (q : Amb n→ℝ) (hq : MemLp q 2 μ) :
      roundContinuousFiber S hS (hq.toLp q)=ᵐ[μ] fun x=>Geometry.tensorCoordinates (stressSource ρ A q x) := by
    filter_upwards [roundContinuousFiber_ae S hS (hq.toLp q),hq.coeFn_toLp] with x hx hy
    rw [hx,hy]
    change (ρ x • skewStressColumn A x) (q x)=Geometry.tensorCoordinates ((ρ x*q x) • A x)
    rw [map_smul]
    change ρ x • (q x • Geometry.tensorCoordinates (A x))=_
    rw [smul_smul]
  have hC' (q : Amb n→Amb n) (hq : MemLp q 2 μ) :
      roundContinuousFiber C hC (hq.toLp q)=ᵐ[μ] fun x=>C x (q x) := by
    filter_upwards [roundContinuousFiber_ae C hC (hq.toLp q),hq.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hTS := roundLp_sq_error_of_limit (((roundContinuousFiber S hS).continuous.tendsto _).comp hU)
    (fun j=>hS' (f j) (hF j)) (hS' w hW)
  have hKS := roundLp_sq_error_of_limit (((roundContinuousFiber C hC).continuous.tendsto _).comp hD)
    (fun j=>hC' (gradS (f j)) (hdF j)) (hC' dw hDW)
  have hTc := actual_tensor_heat_sq_convergence hn hl hTm hVm hTL hVL hTS
  have hKc := actual_vector_heat_sq_convergence hn hl hKm hYm hKL hYL hKS
  let T' j := tensorRotationHeat hn l.toNNReal (T j)
  have hT' j : IsRoundSymmetricTensor (T' j) := heat_symmetric hn _ (hTs j)
  have hEq j : divTensor (T' j)=ᵐ[μ] vectorRotationHeat hn l.toNNReal (K j) := by
    filter_upwards [round_support n] with x hx
    rw [show divTensor (T' j) x=vectorRotationHeat hn l.toNNReal (divTensor (T j)) x from
      divTensor_rotationHeat hn _ (hTs j).smooth x]
    unfold vectorRotationHeat
    apply integral_congr_ae
    apply ae_of_all
    intro g
    change (star g:End n) (divTensor (T j) ((g:End n) x))=(star g:End n) (K j ((g:End n) x))
    rw [show divTensor (T j) ((g:End n) x)=K j ((g:End n) x) from
      round_div_weighted_chargeStress hn pair (hf j) ((Unitary.norm_map g x).trans hx)]
  have hTD : Tendsto (fun j=>∫ x,‖divTensor (T' j) x-vectorRotationHeat hn l.toNNReal Y x‖^2∂μ) atTop (𝓝 0) := by
    apply hKc.congr
    intro j
    apply integral_congr_ae
    filter_upwards [hEq j] with x hx
    rw [hx]
  exact actual_weak_tensor_green_limit hn u hB hu hT'
    (actual_tensor_heat_memLp hn hl hVm (hVL.integrable (by norm_num)))
    (actual_vector_heat_memLp hn hl hYm (hYL.integrable (by norm_num))) hTc hTD

end YauGap.Recovery
