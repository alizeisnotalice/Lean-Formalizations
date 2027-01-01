module

public import Gap.Geometry.CommonSignedParetoW20
public import Gap.Geometry.CommonAngularInitial
public import Gap.Moving.LogSignedAngular

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Transfer
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_retained_charge_measurable (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {W : Amb n → ℝ} (hW : Charge W) :
    Measurable (Function.uncurry (commonRetainedWeight X W)) := by
  let v := Function.uncurry X.scale
  have hv : Measurable v := X.scale_joint_measurable hs.le
  have hZ : Measurable (fun q : ℝ × Amb n => s/q.1^18) :=
    measurable_const.div (measurable_fst.pow_const _)
  have hχ : Measurable (fun q : ℝ × Amb n => sharpHighMovingCutoff s q.1 (X.scale q.1) q.2) := by
    unfold sharpHighMovingCutoff sharpHighScalarCutoff
    exact Measurable.ite (measurableSet_lt measurable_const hv)
      (Real.smoothTransition.continuous.measurable.comp ((hv.div hZ).log.div_const _)) measurable_const
  exact (measurable_const.sub hχ).mul (hW.meas.comp measurable_snd)

set_option maxHeartbeats 1700000 in
theorem common_w20_initial_real (X : CommonPhysicalSources hn p pair s ι)
    {c C T D : ℝ} (B : Transport.Range X c C T) {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T D F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    (hLaw : raw (ρ*W) = X.law) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ᵐ x ∂round n, X.weight x ≤ M) :
    let H := commonRetainedWeight X W
    let I w := RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) (H (Real.exp w) ∘ radial n)
    let O := Iic (Real.log T)
    let E := D*(commonBandLength c C*M*(∑ i ∈ X.indices,X.c i*(X.component i).M^2*
      ∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n))
    IntegrableOn I O ∧ (∫ w in O,I w) ≤ E := by
  intro H I O E
  let μ := volume.restrict O
  let G t := W*F t
  have hD := (m.mask T ⟨B.hT,le_rfl⟩).hd
  have hW' : W =ᵐ[round n] X.weight :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hWL
  have hGc (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (G t) := hW.mul (m.mask _ ht).charge
  have hHc (t : ℝ) (ht : t ∈ Ioc 0 T) : Charge (H t) :=
    (common_cutoff_charges X B.hs ht.1 hW hLaw).2.1
  have hH₀ (t : ℝ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H t x ≤ W x :=
    mul_le_of_le_one_left (hW.pos x hx) (sub_le_self _ (sharpHighScalarCutoff_mem_Icc _ _).1)
  let I₀ w := physicalAngularBoundary hn ρ A 0 (G (Real.exp w)) (H (Real.exp w))
  have hGm : Measurable (Function.uncurry G) := (hW.meas.comp measurable_snd).mul m.meas
  have hHm : Measurable (Function.uncurry H) := common_retained_charge_measurable X B.hs hW
  have hI₀ : Measurable I₀ :=
    (physical_angular_boundary_borel hn pair hGm hHm).comp
      (Real.measurable_exp.prodMk (measurable_const (a := (0:ℝ))))
  have hTime (w : ℝ) (hw : w ∈ O) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hIe : I₀ =ᵐ[μ] I := (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
    physicalAngularBoundary_eq_angularI hn p pair 0 (hGc _ (hTime w hw)) (hHc _ (hTime w hw))
  have hIpos : 0 ≤ᵐ[μ] I := (ae_restrict_mem measurableSet_Iic).mono fun w hw => by
    have ht := hTime w hw
    change 0 ≤ RoundNormal.angularI n hn ρ A 0 (G (Real.exp w) ∘ radial n) (H (Real.exp w) ∘ radial n)
    rw [actual_rotation_angle_zero hn p pair (hGc _ ht) (hHc _ ht)]
    apply integral_nonneg_of_ae
    filter_upwards [round_support n] with x hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le ((hGc _ ht).pos _ hx))
      (mul_nonneg (pair.2.2.2 x hx).1.le ((hHc _ ht).pos _ hx)))
      (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1))
  have hBudget := actual_common_angular_initial_budget B hM hD hUpper G H
    ((ae_time T).mono fun t ht => ⟨hGc _ ht,hHc _ ht,by
      filter_upwards [round_support n,hW'] with x hx hw
      refine ⟨?_,(hH₀ t x hx).trans_eq hw,?_⟩
      · change W x*F t x ≤ D*X.weight x
        rw [← hw,mul_comm D]
        exact mul_le_mul_of_nonneg_left ((m.mask _ ht).sup x hx) (hW.pos _ hx)
      · intro hO
        change W x*F t x = 0
        rw [(m.mask _ ht).van x hx hO,mul_zero]⟩)
  rw [Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map] at hBudget
  have hSet : {w : ℝ | Real.exp w ≤ T} = O := Set.ext fun _ => (Real.le_log_iff_exp_le B.hT).symm
  rw [hSet] at hBudget
  have hB : (∫⁻ w,ENNReal.ofReal (I w) ∂μ) ≤ ENNReal.ofReal E :=
    (lintegral_congr_ae (hIe.symm.mono fun _ h => congrArg ENNReal.ofReal h)).trans_le hBudget
  have hInt : Integrable I μ :=
    ⟨hI₀.aestronglyMeasurable.congr hIe,(hasFiniteIntegral_iff_ofReal hIpos).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hS : 0 ≤ ∑ i ∈ X.indices,X.c i*(X.component i).M^2*
      ∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (X.positive i hi).le (sq_nonneg _))
      (integral_nonneg_of_ae (chargeDefectDensity_nonneg hn pair _))
  have hCoeff : 0 ≤ E := mul_nonneg hD (mul_nonneg (mul_nonneg (commonBandLength_nonneg B.hc B.hcc) hM) hS)
  exact ⟨hInt,(ENNReal.ofReal_le_ofReal_iff hCoeff).mp ((ofReal_integral_eq_lintegral_ofReal hInt hIpos).trans_le hB)⟩

end YauGap.Geometry
