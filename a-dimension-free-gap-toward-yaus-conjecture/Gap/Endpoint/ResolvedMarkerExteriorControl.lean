module

public import Gap.Endpoint.ActualSkewCharge
public import Gap.Endpoint.SkewIntrinsicProducts
public import Gap.Endpoint.WeakActivationEnergy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}

set_option maxHeartbeats 850000 in
/-- The actual second marker and its scaled positive Laplacian
have the precise physical budgets needed for the time-dependent
side of the exterior estimate in (P:22). -/
theorem resolved_marker_exterior_control (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
    let U := roundH2Value F
    let dU := roundH2Gradient F
    let X x := (-δ⁻¹)*(U x-w x)
    let dX x := (-δ⁻¹) • (dU x-dw x)
    let z := roundGraphCorrectedTensor A pair.2.1.continuous s F
    let v := roundGraphNormalDefect A pair.2.1.continuous s F
    let Et := ∫ x,weakStressEnergyDensity A dw x ∂weighted ρ
    let Ev := ∫ x,‖dw x‖^2 ∂round n
    VolumeHOne X dX ∧ (∀ᵐ x ∂round n, U x ∈ Icc 0 1 ∧ |X x| ≤ δ⁻¹) ∧
      (∀ᵐ x ∂round n, s*roundH2D n F x=ρ x*X x) ∧
      (∀ᵐ x ∂round n, (X x)^2 ≤ δ⁻¹^2*(U x+w x)) ∧
      (‖dU‖^2 ≤ Ev) ∧
      ((∫ x,weakStressEnergyDensity A dU x ∂weighted ρ) ≤ Et) ∧
      ((∫ x,weakStressEnergyDensity A dX x ∂weighted ρ) ≤ 4*δ⁻¹^2*Et) ∧
      s⁻¹*(‖z‖^2+‖v‖^2) ≤ δ⁻¹*(s/4*Ev+Et) := by
  let μ := round n
  let τ := weighted ρ
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
  let U := roundH2Value F
  let dU := roundH2Gradient F
  let E := U-w
  let dE := dU-dw
  let X x := (-δ⁻¹)*(U x-w x)
  let dX x := (-δ⁻¹) • (dU x-dw x)
  let F' := (-δ) • F
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s
  let N := roundGraphNormalDefect A pair.2.1.continuous s
  let Et := ∫ x,weakStressEnergyDensity A dw x ∂τ
  let Ev := ∫ x,‖dw x‖^2 ∂μ
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hWB : ∀ᵐ x ∂τ, W x ∈ Icc 0 1 := by
    filter_upwards [hW,hAC.ae_le hwB] with x hx hy
    rw [hx]
    exact hy
  have hU := (actual_resolvent_bounded_laplacian hn p pair hs hδ W hWB).2.mono fun _ hx => hx.1
  obtain ⟨hE,hEB,hQ⟩ := actual_second_marker_residual_jet hn p pair hs hδ W hW hw hwB
  have hX : VolumeHOne X dX := volumeHOne_smul (-δ⁻¹) hE
  have hXB : ∀ᵐ x ∂μ, |X x| ≤ δ⁻¹ := by
    filter_upwards [hEB] with x hx
    change |(-δ⁻¹)*E x| ≤ δ⁻¹
    rw [abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hδ.le) hx
  have hCharge : ∀ᵐ x ∂μ, s*roundH2D n F x=ρ x*X x := by
    have hD := map_smul (roundH2D n) (-δ) F
    filter_upwards [hQ,Lp.coeFn_smul (-δ) (roundH2D n F)] with x hx hy
    change s*roundH2D n F' x=ρ x*E x at hx
    rw [show roundH2D n F' x=(-δ)*(roundH2D n F x) from by rw [hD,hy,Pi.smul_apply]; rfl] at hx
    change s*roundH2D n F x=ρ x*((-δ⁻¹)*E x)
    calc
      _ = (-δ⁻¹)*(s*((-δ)*roundH2D n F x)) := by field_simp [hδ.ne']
      _ = _ := by rw [hx]; ring
  have hX₂ : ∀ᵐ x ∂μ, (X x)^2 ≤ δ⁻¹^2*(U x+w x) := by
    filter_upwards [hU,hwB] with x hx hy
    change (-(δ⁻¹)*(U x-w x))^2 ≤ _
    rw [mul_pow,neg_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (δ⁻¹))
    have hU₂ : (U x)^2 ≤ U x := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    have hw₂ : (w x)^2 ≤ w x := by nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
    nlinarith only [hU₂,hw₂,mul_nonneg hx.1 hy.1]
  obtain ⟨-,-,hEv,hEt,-,hErr⟩ := weak_activation_resolvent_energy hn p pair hs hδ W hW hw
  change ‖dU‖^2 ≤ Ev at hEv
  rw [physicalJetEnergy_eq_integral pair.1.continuous pair.2.1.continuous] at hEt
  change (∫ x,ρ x*weakStressEnergyDensity A dU x ∂μ) ≤ Et at hEt
  rw [← weighted_integral_eq_mul pair] at hEt
  have hEt' : (∫ x,weakStressEnergyDensity A dU x ∂τ) ≤ Et := hEt
  have hDUm := (Lp.memLp dU).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hDWm := hw.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hDcost := skew_intrinsic_vector_cost pair
    (f := fun _ => 1) (g := fun _ => 1) (df := dw) (dg := dU)
    (by simpa using hDUm) (by simpa using hDWm)
  have hDE : (∫ x,weakStressEnergyDensity A dE x ∂τ) ≤ 4*Et := by
    simp only [one_smul,one_pow,one_mul] at hDcost
    have hIU : Integrable (weakStressEnergyDensity A dU) τ := weak_stress_energy_integrable pair hDUm
    have hIW : Integrable (weakStressEnergyDensity A dw) τ := weak_stress_energy_integrable pair hDWm
    rw [integral_add hIU hIW] at hDcost
    have hE' : (∫ x,weakStressEnergyDensity A dE x ∂τ) ≤
        2*((∫ x,weakStressEnergyDensity A dU x ∂τ)+Et) := hDcost
    linarith only [hE',hEt']
  have hDx : (∫ x,weakStressEnergyDensity A dX x ∂τ) ≤ 4*δ⁻¹^2*Et := by
    have hIdent : (∫ x,weakStressEnergyDensity A dX x ∂τ) =
        δ⁻¹^2*(∫ x,weakStressEnergyDensity A dE x ∂τ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        unfold dX dE weakStressEnergyDensity
        rw [map_smul,real_inner_smul_left,real_inner_smul_right]
        change -δ⁻¹*(-δ⁻¹*⟪A x (dU x-dw x),dU x-dw x⟫_ℝ) =
          δ⁻¹^2*⟪A x (dU x-dw x),dU x-dw x⟫_ℝ
        ring
    rw [hIdent]
    exact (mul_le_mul_of_nonneg_left hDE (sq_nonneg (δ⁻¹))).trans_eq (by ring)
  have hRes : s⁻¹*(‖Z F'‖^2+‖N F'‖^2) ≤ δ*(s/4*Ev+Et) :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans hErr
  have hL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : RoundDomain n →L[ℝ] E) : ‖L F'‖^2 = δ^2*‖L F‖^2 := by
    change ‖L ((-δ) • F)‖^2=_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hδ.le,mul_pow]
  rw [hL Z,hL N,← mul_add,← mul_assoc,mul_comm s⁻¹ (δ^2),mul_assoc] at hRes
  have hFin : s⁻¹*(‖Z F‖^2+‖N F‖^2) ≤ δ⁻¹*(s/4*Ev+Et) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
    rw [← mul_assoc (δ^2) δ⁻¹,show δ^2*δ⁻¹=δ by field_simp [hδ.ne']]
    exact hRes
  exact ⟨hX,hU.and hXB,hCharge,hX₂,hEv,hEt',hDx,hFin⟩

end YauGap.Endpoint
