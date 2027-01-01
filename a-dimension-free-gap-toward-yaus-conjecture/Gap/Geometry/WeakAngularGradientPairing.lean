module

public import Gap.Geometry.PhysicalRotationPairBounds
public import Gap.Recovery.RoundHeatHOneConvergence
public import Gap.Angular.WeakHOneProduct
public import Gap.Recovery.AnnulusTimeActual

/-! # The actual weak gradient commutes with the scalar rotation heat -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Heat
open scoped ContDiff Topology InnerProductSpace NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1050000 in
theorem physicalRotationHeatPair_weak_gradient (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {w : Amb n → ℝ} {dw u : Amb n → Amb n} (hw : VolumeHOne w dw) (hu : MemLp u 2 (round n)) :
    physicalRotationHeatPair angularVectorAction hn l u dw =
      ∫ x,⟪u x,gradS (heatApply (kernel n) l w) x⟫_ℝ ∂round n := by
  let μ := round n
  let ν := tensorHeatLaw n hn l.toNNReal
  let : IsProbabilityMeasure ν := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure ν := inferInstance
  let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let : SFinite ν := inferInstance
  let P := heatApply (kernel n) l
  let U := hu.toLp u
  obtain ⟨hw₂,hd₂,F,hFs,hMass,hGrad⟩ := hw
  have hF₂ (j : ℕ) : MemLp (F j) 2 μ := memLp_roundSupport (round_support n) (hFs j).continuous
  have hdF₂ (j : ℕ) : MemLp (gradS (F j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hFs j)).continuous
  have hF₁ (j : ℕ) : Integrable (F j) μ := (hF₂ j).integrable (by norm_num)
  have hw₁ : Integrable w μ := hw₂.integrable (by norm_num)
  have hLone : Tendsto (fun j => ∫ x,|F j x-w x| ∂μ) atTop (𝓝 0) :=
    tendsto_integral_abs_of_tendsto_integral_sq (fun _ => μ) (fun j x => F j x-w x)
      (by norm_num : (0:ℝ) ≤ 1) (fun _ => by rw [measure_univ,ENNReal.toReal_one])
      (fun j => ((hF₁ j).sub hw₁).abs) (fun j => ((hF₂ j).sub hw₂).integrable_sq) hMass
  have hPF (j : ℕ) : ContDiff ℝ ∞ (P (F j)) := round_heatApply_smooth_integrable hn hl (hF₁ j)
  have hPw : ContDiff ℝ ∞ (P w) := round_heatApply_smooth_integrable hn hl hw₁
  have hdPF (j : ℕ) : MemLp (gradS (P (F j))) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hPF j)).continuous
  have hdPw : MemLp (gradS (P w)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS hPw).continuous
  have hIn := tendsto_toLp_of_norm_sq_difference hdF₂ hd₂ hGrad
  have hOut := tendsto_toLp_of_norm_sq_difference hdPF hdPw
    (tendsto_round_heat_grad_of_lone hn hl hw₁ hF₁ hLone)
  let B := angularVectorPair ν U
  have hBl := B.continuous.tendsto (hd₂.toLp dw) |>.comp hIn
  have hBr := (continuous_const.inner continuous_id : Continuous (fun V : Lp (Amb n) 2 μ => ⟪U,V⟫_ℝ)).tendsto
    (hdPw.toLp _) |>.comp hOut
  have he (j : ℕ) : B ((hdF₂ j).toLp _) = ⟪U,(hdPF j).toLp _⟫_ℝ := by
    unfold B angularVectorPair
    rw [weakRotationVolumePair_eq _ _ _ _ hu.coeFn_toLp (hdF₂ j).coeFn_toLp,L2.inner_def]
    let g := gradS (F j)
    let M (k : TensorRotationGroup n) (x : Amb n) := ⟪u x,angularVectorAction k (g ((k : End n) x))⟫_ℝ
    have hM : Integrable (Function.uncurry (fun x k => M k x)) (μ.prod ν) := by
      have hG : Continuous (fun q : Amb n × TensorRotationGroup n =>
          angularVectorAction q.2 (g ((q.2 : End n) q.1))) :=
        angularVectorAction_continuous.comp (continuous_snd.prodMk
          ((contDiff_gradS (hFs j)).continuous.comp
            ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst)))
      let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
      have hS : IsCompact S := isCompact_sphere _ _
      obtain ⟨C,hC⟩ := (hS.prod (isCompact_univ (X := TensorRotationGroup n))).exists_bound_of_continuousOn hG.continuousOn
      have hSupp : ∀ᵐ q ∂μ.prod ν, (q : Amb n × TensorRotationGroup n).1 ∈ S :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          ((round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx)
      have hI := (hu.integrable (by norm_num : (1:ENNReal) ≤ 2)).norm.const_mul (max C 0)
      have hJ : Integrable (fun q : Amb n × TensorRotationGroup n => (max C 0)*‖u q.1‖) (μ.prod ν) :=
        measurePreserving_fst.integrable_comp_of_integrable hI
      have hm : AEStronglyMeasurable (fun q : Amb n × TensorRotationGroup n => M q.2 q.1) (μ.prod ν) :=
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).inner
          hG.aestronglyMeasurable
      refine hJ.mono' hm ?_
      filter_upwards [hSupp] with q hq
      calc
        _ ≤ ‖u q.1‖*‖angularVectorAction q.2 (g ((q.2 : End n) q.1))‖ := norm_inner_le_norm _ _
        _ ≤ _ := by
          rw [mul_comm (max C 0)]
          exact mul_le_mul_of_nonneg_left ((hC q ⟨hq,mem_univ _⟩).trans (le_max_left _ _)) (norm_nonneg _)
    change (∫ k,∫ x,M k x ∂μ ∂ν) = _
    rw [← integral_integral_swap hM]
    apply integral_congr_ae
    filter_upwards [round_support n,hu.coeFn_toLp,(hdPF j).coeFn_toLp] with x hx hUx hPx
    rw [show U x = u x from hUx,hPx]
    have hHeat := (gradS_rotationHeat hn l.toNNReal (hFs j) x).symm.trans
      (gradS_scalarRotationHeat_eq_heatApply hn hl (hFs j) hx)
    change vectorRotationHeat hn l.toNNReal g x = gradS (P (F j)) x at hHeat
    rw [← hHeat]
    let C := innerSL ℝ (u x)
    have hC : Integrable (fun k : TensorRotationGroup n => angularVectorAction k (g ((k : End n) x))) ν :=
      (angularVectorAction_continuous.comp (continuous_id.prodMk
        ((contDiff_gradS (hFs j)).continuous.comp (continuous_subtypeVal.clm_apply continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    exact C.integral_comp_comm hC
  have hVal : B (hd₂.toLp dw) = ⟪U,hdPw.toLp _⟫_ℝ :=
    tendsto_nhds_unique hBl (hBr.congr fun j => (he j).symm)
  unfold physicalRotationHeatPair
  rw [← weakRotationVolumePair_eq _ angularVectorAction_continuous.measurable angularVectorAction_isometry _
    hu.coeFn_toLp hd₂.coeFn_toLp]
  change B (hd₂.toLp dw) = _
  rw [hVal,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hdPw.coeFn_toLp] with x hx hy
  rw [show U x = u x from hx,hy]

theorem physicalRotationHeatPair_weak_stress_gradient (hn : 0 < n)
    (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l) {W : Amb n → ℝ}
    {dW u : Amb n → Amb n} (hW : VolumeHOne W dW) (hu : MemLp u 2 (round n)) :
    physicalRotationHeatPair angularVectorAction hn l u (angularWeakGradient ρ W dW) =
      ∫ x,⟪u x,gradS (stressHeatApply (weighted ρ) W l) x⟫_ℝ ∂round n := by
  have hh : VolumeHOne (ρ*W) (angularWeakGradient ρ W dW) := by
    rw [mul_comm ρ W]
    exact volumeHOne_mul_smooth hW h.1
  rw [physicalRotationHeatPair_weak_gradient hn hl hh hu]
  have he : stressHeatApply (weighted ρ) W l = heatApply (kernel n) l (ρ*W) :=
    funext (stressHeatApply_eq_round_heatApply_weight hn h W hl)
  rw [he]

end YauGap.Geometry
