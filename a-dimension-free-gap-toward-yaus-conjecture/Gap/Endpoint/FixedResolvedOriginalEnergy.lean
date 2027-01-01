module

public import Gap.Endpoint.FixedResolvedExteriorControl
public import Gap.Angular.WeakChargeMixedGreen

@[expose] public noncomputable section

namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace
variable {n : ℕ} {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}

/-- The physical H¹ source pairing on the original weighted second-order graph. -/
theorem weighted_stress_green_HOne (hn : 0<n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (v : RoundDomain n) :
    ⟪weightedH2L p A pair.2.1.continuous v,W⟫_ℝ =
      ∫ x,⟪A x (dw x),roundH2Gradient v x⟫_ℝ ∂weighted ρ := by
  rw [← weakChargeMixed_green_HOne hn pair hw v,weakChargeMixed,L2.inner_def,L2.inner_def,
    weighted_integral_eq_mul pair]
  have hW' := (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hW
  have hL' : weightedH2L p A pair.2.1.continuous v =ᵐ[round n] roundH2L A pair.2.1.continuous v :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (p.volumeToWeighted_ae _)
  apply integral_congr_ae
  filter_upwards [hW',hL',(weakCharge_representatives pair hw.1.coeFn_toLp).1] with x hx hL hG
  rw [hx,hL,hG]
  simp only [Real.inner_apply, Pi.mul_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- A sharper exterior bound: only the original stress mass plus energy
of the input appears in the quantitative estimate, not its volume gradient.
The actual H¹ graph is retained as a regularity hypothesis. -/
theorem fixed_resolved_original_energy (hn : 0<n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ B : ℝ} (hs : 0<s) (hδ : 0<δ) (hB : 0≤B)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, |w x|≤B) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
    let U := roundH2Value F
    let dU := roundH2Gradient F
    let X x := δ⁻¹*(w x-U x)
    let dX x := δ⁻¹ • (dw x-dU x)
    let Et := ∫ x,weakStressEnergyDensity A dw x ∂weighted ρ
    VolumeHOne X dX ∧ (∀ᵐ x ∂round n, |U x|≤B ∧ |X x|≤2*B/δ) ∧
      (∀ᵐ x ∂round n,s*roundH2D n F x=ρ x*X x) ∧
      (∫ x,exteriorVolumeDensity pair s F x ∂round n) ≤ 2*δ⁻¹*(‖W‖^2+Et) ∧
      ((∫ x,weakStressEnergyDensity A dU x ∂weighted ρ)≤Et) ∧
      ((∫ x,weakStressEnergyDensity A dX x ∂weighted ρ)≤4*δ⁻¹^2*Et) := by
  intro F U dU X dX Et
  let τ:=weighted ρ
  let μ:=round n
  let V:=weightedH2Value p
  let L:=weightedH2L p A pair.2.1.continuous
  let Y:=weightedH2X p pair.1.continuous s
  let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s
  let N:=roundGraphNormalDefect A pair.2.1.continuous s
  obtain ⟨hX,hBound,hCharge,_,hEF,hEX⟩:=fixed_resolved_exterior_control hn p pair hs hδ hB W hW hw hwB
  obtain ⟨hEq,hMass,_,_,_,_⟩:=weak_activation_resolvent_energy hn p pair hs hδ W hW hw
  change Y ((-δ) • F)=V F-W at hEq
  rw [map_smul] at hEq
  have hRes: δ • Y F=W-V F:=by
    have he:=congrArg Neg.neg hEq
    simpa only [neg_smul,neg_neg,neg_sub] using he
  have hD : MemLp dU 2 τ := (Lp.memLp dU).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hDW : MemLp dw 2 τ := hw.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hE : ⟪L F,V F⟫_ℝ=∫ x,weakStressEnergyDensity A dU x∂τ:=by
    rw [←physicalJetEnergy_graph_eq hn p pair,physicalJetEnergy_eq_integral,weighted_integral_eq_mul pair]
    rfl
  have hM : 2*|⟪L F,W⟫_ℝ|≤Et+⟪L F,V F⟫_ℝ:=by
    rw [weighted_stress_green_HOne hn p pair W hW hw,hE]
    exact weak_stress_pair_abs_le pair hDW hD
  have hPos : 0≤⟪L F,V F⟫_ℝ:=by
    rw [hE]
    exact integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)
  have hJ : δ*⟪L F,Y F⟫_ℝ=⟪L F,W⟫_ℝ-⟪L F,V F⟫_ℝ:=by
    rw [←real_inner_smul_right,hRes,inner_sub_right]
  have hMix: δ*⟪L F,Y F⟫_ℝ≤Et/2:=by linarith only [hJ,hM,hPos,le_abs_self ⟪L F,W⟫_ℝ]
  have hMix' : ⟪L F,Y F⟫_ℝ≤δ⁻¹*Et/2:=by
    apply le_of_mul_le_mul_left _ hδ
    rw [←mul_div_assoc,←mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
    exact hMix
  have hVol : ⟪V F,Y F⟫_ℝ=s*‖dU‖^2:=by
    rw [weighted_graph_green hn pair p s,real_inner_self_eq_norm_sq]
  have hM' : δ*⟪V F,Y F⟫_ℝ=⟪V F,W⟫_ℝ-‖V F‖^2:=by
    rw [←real_inner_smul_right,hRes,inner_sub_right,real_inner_self_eq_norm_sq]
  have hCS:=real_inner_le_norm (V F) W
  have hMass' : δ*⟪V F,Y F⟫_ℝ≤‖W‖^2:=by
    nlinarith only [hM',hCS,sq_nonneg (‖V F‖-‖W‖),sq_nonneg ‖V F‖]
  have hVol' : s*‖dU‖^2≤δ⁻¹*‖W‖^2:=by
    rw [hVol] at hMass'
    apply le_of_mul_le_mul_left _ hδ
    rw [show δ*(δ⁻¹*‖W‖^2)=‖W‖^2 by field_simp [hδ.ne']]
    simpa only [mul_assoc] using hMass'
  have hID := round_graph_corrected_identity hn p pair hs F
  change ‖Z F‖^2+‖N F‖^2=2*s*(⟪L F,Y F⟫_ℝ-⟪V F,Y F⟫_ℝ/2) at hID
  have hVpos:0≤⟪V F,Y F⟫_ℝ:=by rw [hVol];positivity
  have hZN : s⁻¹*(‖Z F‖^2+‖N F‖^2)≤δ⁻¹*Et:=by
    rw [hID,show s⁻¹*(2*s*(⟪L F,Y F⟫_ℝ-⟪V F,Y F⟫_ℝ/2)) =
      2*(⟪L F,Y F⟫_ℝ-⟪V F,Y F⟫_ℝ/2) by field_simp [hs.ne']]
    linarith only [hMix',hVpos]
  refine ⟨hX,hBound,hCharge,?_,hEF,hEX⟩
  have hZi := (Lp.memLp (Z F)).integrable_norm_pow (p:=2) (by norm_num)
  have hNi := (Lp.memLp (N F)).integrable_norm_pow (p:=2) (by norm_num)
  have hGi := (Lp.memLp dU).integrable_norm_pow (p:=2) (by norm_num)
  have hZNorm:‖Z F‖^2=∫ x,‖Z F x‖^2∂μ:=lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  have hNNorm:‖N F‖^2=∫ x,‖N F x‖^2∂μ:=lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  have hGNorm:‖dU‖^2=∫ x,‖dU x‖^2∂μ:=lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  change (∫ x,(2/s)*(‖Z F x‖^2+‖N F x‖^2)+2*s*‖dU x‖^2∂μ)≤_
  have hIntZN : Integrable (fun x=>(2/s)*(‖Z F x‖^2+‖N F x‖^2)) μ := (hZi.add hNi).const_mul _
  have hIntG : Integrable (fun x=>2*s*‖dU x‖^2) μ := hGi.const_mul _
  rw [integral_add hIntZN hIntG,integral_const_mul,
    integral_const_mul,integral_add hZi hNi,←hZNorm,←hNNorm,←hGNorm]
  have hh:=mul_le_mul_of_nonneg_left hZN (by norm_num:(0:ℝ)≤2)
  have hk:=mul_le_mul_of_nonneg_left hVol' (by norm_num:(0:ℝ)≤2)
  convert add_le_add hh hk using 1 <;> ring

end YauGap.Endpoint
