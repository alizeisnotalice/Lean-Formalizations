module

public import Gap.Endpoint.ActualResidualJet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}

set_option maxHeartbeats 640000 in
/-- A bounded signed resolvent input in the physical first graph yields
the bounded graph function and the bounded first jet of its actual
scaled positive Laplacian. This applies to the signed masks at fixed
order and to the positive tail masks. -/
theorem signed_resolved_first_jet (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ B : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, |w x| ≤ B) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
    let U := roundH2Value F
    let dU := roundH2Gradient F
    let X x := δ⁻¹*(w x-U x)
    let dX x := δ⁻¹ • (dw x-dU x)
    VolumeHOne X dX ∧ (∀ᵐ x ∂round n, |U x| ≤ B ∧ |X x| ≤ 2*B/δ) ∧
      ∀ᵐ x ∂round n, s*roundH2D n F x=ρ x*X x := by
  let μ := round n
  let τ := weighted ρ
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
  let U := roundH2Value F
  let dU := roundH2Gradient F
  let X x := δ⁻¹*(w x-U x)
  let dX x := δ⁻¹ • (dw x-dU x)
  let P := obstacleValueResolvent hn p pair hs hδ
  let V := weightedH2Value p F
  have hP : P W=V := obstacleValueResolvent_eq_physical hn p pair hs hδ W
  have hA := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hAR := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hWB : ∀ᵐ x ∂τ, |W x| ≤ B := by
    filter_upwards [hW,hA.ae_le hwB] with x hx hy
    rw [hx]
    exact hy
  have hLo : ∀ᵐ x ∂τ, Lp.const 2 τ (-B) x ≤ W x := by
    filter_upwards [hWB,Lp.coeFn_const 2 τ (-B)] with x hx hy
    rw [hy]
    exact (abs_le.mp hx).1
  have hHi : ∀ᵐ x ∂τ, W x ≤ Lp.const 2 τ B x := by
    filter_upwards [hWB,Lp.coeFn_const 2 τ B] with x hx hy
    rw [hy]
    exact (abs_le.mp hx).2
  have hl := obstacleValueResolvent_mono hn p pair hs hδ hLo
  have hh := obstacleValueResolvent_mono hn p pair hs hδ hHi
  rw [obstacleValueResolvent_const hn p pair hs hδ,hP] at hl hh
  have hVB : ∀ᵐ x ∂τ, |V x| ≤ B := by
    filter_upwards [hl,hh,Lp.coeFn_const 2 τ (-B),Lp.coeFn_const 2 τ B] with x hl hh hL hH
    change Lp.const 2 τ (-B) x ≤ V x at hl
    change V x ≤ Lp.const 2 τ B x at hh
    rw [hL] at hl
    rw [hH] at hh
    exact abs_le.mpr ⟨hl,hh⟩
  have hRep₀ : V =ᵐ[τ] U := p.volumeToWeighted_ae U
  have hRep : V =ᵐ[μ] U := hAR.ae_le hRep₀
  have hUB : ∀ᵐ x ∂μ, |U x| ≤ B := by
    filter_upwards [hRep,hAR.ae_le hVB] with x hx hy
    rw [← hx]
    exact hy
  have hX : VolumeHOne X dX := by
    have hF := roundDomain_volumeHOne_bounded F hUB
    have hB' := volumeHOne_add hw (volumeHOne_smul (-1) hF)
    refine volumeHOne_smul δ⁻¹ (volumeHOne_congr_ae hB'
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_))
    · change w x+(-1:ℝ)*U x=w x-U x
      ring
    · change dw x+(-1:ℝ) • dU x=dw x-dU x
      rw [neg_one_smul,sub_eq_add_neg]
  have hXB : ∀ᵐ x ∂μ, |X x| ≤ 2*B/δ := by
    filter_upwards [hwB,hUB] with x hx hy
    unfold X
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy))
      (inv_nonneg.mpr hδ.le)).trans_eq (by ring)
  have hShift : V+weightedH2X p pair.1.continuous (δ*s) F=W :=
    (weightedGraphShift_apply hn p pair.1.continuous (mul_pos hδ hs) F).symm.trans
      ((weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).apply_symm_apply W)
  have hSh : ∀ᵐ x ∂μ, V x+weightedH2X p pair.1.continuous (δ*s) F x=W x :=
    hAR.ae_le ((Lp.coeFn_add V _).symm.trans (hShift ▸ EventuallyEq.rfl))
  refine ⟨hX,hUB.and hXB,?_⟩
  filter_upwards [hSh,hRep,hAR.ae_le hW,weightedH2X_volume_charge p pair (δ*s) F] with x hS hR hW₀ hC
  rw [hR,hW₀] at hS
  have hXv : weightedH2X p pair.1.continuous (δ*s) F x=w x-U x := by linarith only [hS]
  rw [hXv] at hC
  change s*roundH2D n F x=ρ x*(δ⁻¹*(w x-U x))
  have hEq : δ*(s*roundH2D n F x)=ρ x*(w x-U x) := by
    nlinarith only [hC]
  apply le_antisymm <;> apply le_of_mul_le_mul_left _ hδ <;> rw [hEq] <;> field_simp [hδ.ne'] <;> rfl

end YauGap.Endpoint
