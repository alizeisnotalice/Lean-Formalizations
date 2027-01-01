module

public import Gap.Endpoint.ExteriorCostDomination
public import Gap.Endpoint.SignedResolvedFirstJet
public import Gap.Endpoint.WeakActivationEnergy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}

set_option maxHeartbeats 800000 in
/-- The dimension-free P22 spatial-cost budget for a fixed signed mask
or tail input in the physical weak first graph. The resolvent identity
keeps the actual positive volume Laplacian. -/
theorem fixed_resolved_exterior_control (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ B : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, |w x| ≤ B) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
    let U := roundH2Value F
    let dU := roundH2Gradient F
    let X x := δ⁻¹*(w x-U x)
    let dX x := δ⁻¹ • (dw x-dU x)
    let Ev := s*(∫ x,‖dw x‖^2 ∂round n)
    let Et := ∫ x,weakStressEnergyDensity A dw x ∂weighted ρ
    VolumeHOne X dX ∧ (∀ᵐ x ∂round n, |U x| ≤ B ∧ |X x| ≤ 2*B/δ) ∧
      (∀ᵐ x ∂round n, s*roundH2D n F x=ρ x*X x) ∧
      (∫ x,exteriorVolumeDensity pair s F x ∂round n) ≤ (2+2*δ⁻¹)*(Ev+Et) ∧
      ((∫ x,weakStressEnergyDensity A dU x ∂weighted ρ) ≤ Et) ∧
      ((∫ x,weakStressEnergyDensity A dX x ∂weighted ρ) ≤ 4*δ⁻¹^2*Et) := by
  let μ := round n
  let τ := weighted ρ
  let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
  let U := roundH2Value F
  let dU := roundH2Gradient F
  let dE x := dw x-dU x
  let dX x := δ⁻¹ • (dw x-dU x)
  let F' := (-δ) • F
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s
  let N := roundGraphNormalDefect A pair.2.1.continuous s
  let Et := ∫ x,weakStressEnergyDensity A dw x ∂τ
  let Ev := ∫ x,‖dw x‖^2 ∂μ
  obtain ⟨hX,hBv,hCharge⟩ := signed_resolved_first_jet hn p pair hs hδ hB W hW hw hwB
  obtain ⟨-,-,hEv,hEt,-,hErr⟩ := weak_activation_resolvent_energy hn p pair hs hδ W hW hw
  change ‖dU‖^2 ≤ Ev at hEv
  rw [physicalJetEnergy_eq_integral pair.1.continuous pair.2.1.continuous] at hEt
  change (∫ x,ρ x*weakStressEnergyDensity A dU x ∂μ) ≤ Et at hEt
  rw [← weighted_integral_eq_mul pair] at hEt
  have hDUm := (Lp.memLp dU).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hDWm := hw.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hDcost := skew_intrinsic_vector_cost pair
    (f := fun _ => 1) (g := fun _ => 1) (df := dU) (dg := dw)
    (by simpa using hDWm) (by simpa using hDUm)
  have hDE : (∫ x,weakStressEnergyDensity A dE x ∂τ) ≤ 4*Et := by
    simp only [one_smul,one_pow,one_mul] at hDcost
    have hIU : Integrable (weakStressEnergyDensity A dU) τ := weak_stress_energy_integrable pair hDUm
    have hIW : Integrable (weakStressEnergyDensity A dw) τ := weak_stress_energy_integrable pair hDWm
    rw [integral_add hIW hIU] at hDcost
    change (∫ x,weakStressEnergyDensity A dE x ∂τ) ≤
      2*(Et+(∫ x,weakStressEnergyDensity A dU x ∂τ)) at hDcost
    linarith only [hDcost,hEt]
  have hDx : (∫ x,weakStressEnergyDensity A dX x ∂τ) ≤ 4*δ⁻¹^2*Et := by
    have hIdent : (∫ x,weakStressEnergyDensity A dX x ∂τ) =
        δ⁻¹^2*(∫ x,weakStressEnergyDensity A dE x ∂τ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        unfold dX dE weakStressEnergyDensity
        rw [map_smul,real_inner_smul_left,real_inner_smul_right]
        change δ⁻¹*(δ⁻¹*⟪A x (dw x-dU x),dw x-dU x⟫_ℝ) =
          δ⁻¹^2*⟪A x (dw x-dU x),dw x-dU x⟫_ℝ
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
  refine ⟨hX,hBv,hCharge,?_,hEt,hDx⟩
  have hZ := (Lp.memLp (Z F)).integrable_norm_pow (p := 2) (by norm_num)
  have hN := (Lp.memLp (N F)).integrable_norm_pow (p := 2) (by norm_num)
  have hG := (Lp.memLp dU).integrable_norm_pow (p := 2) (by norm_num)
  change (∫ x,(2/s)*(‖Z F x‖^2+‖N F x‖^2)+2*s*‖dU x‖^2 ∂μ) ≤
    (2+2*δ⁻¹)*(s*Ev+Et)
  have hZN : Integrable (fun x => (2/s)*(‖Z F x‖^2+‖N F x‖^2)) μ :=
    (hZ.add hN).const_mul _
  have hZNorm : ‖Z F‖^2 = ∫ x,‖Z F x‖^2 ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  have hNNorm : ‖N F‖^2 = ∫ x,‖N F x‖^2 ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  have hdNorm : ‖dU‖^2 = ∫ x,‖dU x‖^2 ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
  rw [integral_add hZN (hG.const_mul _),integral_const_mul,integral_const_mul,integral_add hZ hN,
    ← hZNorm,← hNNorm,← hdNorm]
  have hEv₀ : 0 ≤ Ev := integral_nonneg fun _ => sq_nonneg _
  have hEt₀ : 0 ≤ Et := integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
  have hh := mul_le_mul_of_nonneg_left hFin (by norm_num : (0:ℝ) ≤ 2)
  have hh' := mul_le_mul_of_nonneg_left hEv (by positivity : 0 ≤ 2*s)
  have hNum : 0 ≤ s*Ev*δ⁻¹ := by positivity
  rw [show (2/s)*(‖Z F‖^2+‖N F‖^2)=2*(s⁻¹*(‖Z F‖^2+‖N F‖^2)) by ring]
  nlinarith only [hh,hh',hNum,hEt₀]

end YauGap.Endpoint
