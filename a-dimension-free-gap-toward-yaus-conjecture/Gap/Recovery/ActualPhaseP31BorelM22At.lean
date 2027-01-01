module
public import Gap.Recovery.ActualPhaseP31WeakRoughM22
public import Gap.Recovery.ActualPhaseP31ProjectedJetLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ G b w W : Amb n→ℝ}
  {A : Amb n→End n} {dG db dw : Amb n→Amb n} {s δ M l : ℝ}

set_option maxHeartbeats 3000000 in
/-- Actual before-time M22 on the Borel moving charge, real weak marker
and actual graph primitive. The projected tensor and weak divergence
are the actual rotation averages, neither a smooth replacement nor an
unverified differential operator on a rough function. -/
theorem actual_borel_round_M22_at (hn : 0<n) (pair : SmoothPair ρ A)
    (hs : 0<s) (hl : 0<l) (hδ : 0<δ) (hM : 0≤M) (u v : RoundDomain n)
    (hu : ∀ᵐ x∂round n,|roundH2Value u x|≤M)
    (hv : ∀ᵐ x∂round n,|roundH2Value v x|≤M)
    (hG : VolumeHOne G dG) (hb : VolumeHOne b db) (hw : VolumeHOne w dw)
    (hGB : ∀ᵐ x∂round n,|G x|≤M) (hbB : ∀ᵐ x∂round n,|b x|≤M)
    (hwB : ∀ᵐ x∂round n,|w x|≤M)
    (hWB : ∀ᵐ x∂round n,W x∈Icc 0 M) (hWm : MemLp W 2 (round n))
    (hwm : Measurable w) (hdwm : Measurable dw)
    (hw0 : ∀ᵐ x∂round n,0≤w x) (hwz : ∀ᵐ x∂round n,w x=0→dw x=0)
    (hJ0 : Integrable (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)) (round n))
    (hCharge : ∀ᵐ x∂round n,s*roundH2D n u x=ρ x*b x)
    (heq : ∀ᵐ x∂round n,δ*b x=G x-roundH2Value u x)
    (hdEq : ∀ᵐ x∂round n,δ • db x=dG x-roundH2Gradient u x)
    (hSup : ∀ᵐ x∂round n,(G x=0 ∧ dG x=0)∨1≤M*W x)
    (hGW : ∀ᵐ x∂round n,(G x)^2≤M*W x) :
    let U:=tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A w)
    let p:=scalarRotationHeat hn l.toNNReal (ρ*w)
    let J:=scalarRotationHeat hn l.toNNReal (fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x))
    let F:=roundH2Value u
    let L:=roundH2Value v
    let dF:=roundH2Gradient u
    let dL:=roundH2Gradient v
    let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
    let Zo x:=Geometry.tensorCoordinates (s • roundH2Hess v x+(ρ x*w x) • complement A x-U x)
    let E (V : Amb n→Amb n) x:=ρ x*⟪A x (V x),V x⟫_ℝ
    let costZ:=(∫ x,‖Zo x‖^2∂round n)+(∫ x,‖Z x‖^2∂round n)+
      (∫ x,(ρ x*w x)^2*(1-hsSq (complement A x))∂round n)+
      (∫ x,(ρ x*b x)^2*(1-hsSq (complement A x))∂round n)
    let costV:=(∫ x,‖dL x‖^2∂round n)+(∫ x,‖dF x‖^2∂round n)
    let costA:=∫ x,W x*ρ x*angle A U p x∂round n
    let costC:=2*M*((∫ x,E dw x∂round n)+(∫ x,E dF x∂round n))+
      (M^2/2)*(∫ x,J x∂round n)+δ⁻¹*M*((∫ x,E dG x∂round n)+(∫ x,E dF x∂round n)+
        2*M*(∫ x,W x*E dL x∂round n))+M*((∫ x,E db x∂round n)+(∫ x,E dF x∂round n))
    (∫ x,⟪projected U p x (dF x),dF x⟫_ℝ∂round n)+
      δ⁻¹*s⁻¹*(∫ x,F x^2*ρ x*angle A U p x∂round n)≤
      4*M*s⁻¹*costZ+4*M*s*costV+M*δ⁻¹*s⁻¹*costA+2*costC := by
  intro U p J
  let μ:=round n
  let F:=ρ*w
  let P:=projected U p
  let D:=vectorRotationHeat hn l.toNNReal (fun x=>ρ x • A x (dw x))
  let N:=fun x=>ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)
  have hFm : Measurable F := pair.1.continuous.measurable.mul hwm
  have hFL : MemLp F 2 μ := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hw.1
    (norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn).choose_spec
  have hFI := hFL.integrable (by norm_num)
  have hpA : p=ᵐ[μ] heatApply (kernel n) l F := (round_support n).mono fun x hx=>
    scalarRotationHeat_eq_heatApply_borel hn hl hFm hx
  have hpC := (round_heatApply_smooth_integrable hn hl hFI).continuous
  have hpL : MemLp p 2 μ := (memLp_roundSupport (round_support n) hpC).ae_eq hpA.symm
  have hU0 := normalCharge_rotation_heat_integrable hn hl pair hwm hFI
  have hUL := (tensorCoordinatesCLM n).comp_memLp' (normalCharge_rotation_heat_memLp hn hl pair hwm hFI)
  have hPm : AEStronglyMeasurable P μ := (hpL.aestronglyMeasurable.smul continuous_proj.aestronglyMeasurable).sub hU0.1.aestronglyMeasurable
  have hPtrue : P=ᵐ[μ] tensorRotationHeat hn l.toNNReal (stressSource ρ A w) :=
    (round_support n).mono fun x hx=>actual_projected_heat_eq hn hl pair hwm hw.1 hx
  have hTm : Measurable (stressSource ρ A w) := hFm.smul pair.2.1.continuous.measurable
  have hTL := actual_projected_source_coordinate_memLp pair hw.1
  obtain ⟨BP,hPB⟩ := actual_tensor_heat_opBound hn hl hTm (hTL.integrable (by norm_num))
  have hPB' : ∀ᵐ x∂μ,‖P x‖≤BP := by
    filter_upwards [hPtrue,hPB] with x hx hy
    rwa [hx]
  let C x:=ρ x • A x
  have hC : Continuous C := pair.1.continuous.smul pair.2.1.continuous
  have hYm : Measurable (fun x=>C x (dw x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hC.measurable.prodMk hdwm)
  have hYL := phase_memLp_fiber hw.2.1 hC
  have hDL := actual_vector_heat_memLp hn hl hYm (hYL.integrable (by norm_num))
  have hθm : AEStronglyMeasurable (fun x=>ρ x*angle A U p x) μ := by
    unfold angle
    exact pair.1.continuous.aestronglyMeasurable.mul (hpL.aestronglyMeasurable.sub
      (((tensorCoordinatesCLM n).continuous.comp (continuous_complement pair.2.1.continuous)).aestronglyMeasurable.inner
        hUL.aestronglyMeasurable))
  have hFabs : Integrable (fun x=>ρ x*|w x|) μ := hFI.norm.congr ((round_support n).mono fun x hx=>by
    change ‖ρ x*w x‖=ρ x*|w x|
    rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le,Real.norm_eq_abs])
  obtain ⟨bρ,hbρ⟩ := norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  obtain ⟨bp,hbp⟩ := norm_ae_bounded_round (round_support n) hpC.continuousOn
  obtain ⟨bu,hbu⟩ := norm_ae_bounded_round (round_support n) (round_heatApply_smooth_integrable hn hl hFabs).continuous.continuousOn
  have hθB : ∀ᵐ x∂μ,‖ρ x*angle A U p x‖≤max bρ 0*(max bp 0+max bu 0) := by
    filter_upwards [round_support n,hpA,hbρ,hbp,hbu] with x hx hpA hρ hbp hbu
    have hB : ‖Geometry.tensorCoordinates (complement A x)‖≤1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      exact (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1).trans_eq (by norm_num)
    have hU' : ‖Geometry.tensorCoordinates (U x)‖≤max bu 0 := (hU0.2.1 x hx).trans ((le_abs_self _).trans (hbu.trans (le_max_left _ _)))
    have hP' : ‖p x‖≤max bp 0 := by rw [hpA];exact hbp.trans (le_max_left _ _)
    have hN : |⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ|≤max bu 0 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hB).trans hU')
    rw [norm_mul]
    apply mul_le_mul (hρ.trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
    change |p x - ⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ|≤_
    exact (abs_sub _ _).trans (add_le_add hP' hN)
  have hGreen :
      (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ)=
        -(∫ x,roundH2Value u x*⟪D x,roundH2Gradient u x⟫_ℝ∂μ)-
        ∫ x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ := by
    have he1 : (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ)=
      ∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ := by
      apply integral_congr_ae;filter_upwards [hPtrue] with x hx;rw [hx]
    have he2 : (∫ x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ)=
      ∫ x,⟪tensorRotationHeat hn l.toNNReal (stressSource ρ A w) x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂μ := by
      apply integral_congr_ae;filter_upwards [hPtrue] with x hx;rw [hx]
    rw [he1,he2]
    exact actual_projected_weak_green hn hl pair hwm hdwm hw u hM hu
  have hNm : Measurable N := pair.1.continuous.measurable.mul
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (pair.2.1.continuous.measurable.prodMk hdwm)).inner hdwm |>.div hwm)
  have hFish := (actual_weak_source_fisher pair hw0 hwz).rotate hn hl hTm hYm hNm
    (hTL.integrable (by norm_num)) (hYL.integrable (by norm_num)) hJ0
  have hFish' : ActualWeakFisher P D J := by
    refine ⟨?_,hFish.nonneg,?_⟩
    · filter_upwards [hPtrue,hFish.positive] with x hx hy
      rwa [hx]
    · filter_upwards [hPtrue,hFish.bound] with x hx hy
      rwa [hx]
  have hJi : Integrable J μ := ((rotation_marginal hn l.toNNReal).integrable_comp_of_integrable hJ0).integral_prod_left
  exact weak_round_M22_rough_at hn pair hs hδ hM u v hu hv hG hb hw hGB hbB hwB hWB hWm
    hUL hpL hPm hPB' hDL hθm hθB hGreen hCharge heq hdEq hSup hGW
    (actual_heat_angle_nonneg hn hl pair hwm hw.1 hw0) hFish' hJi

end YauGap.Recovery
