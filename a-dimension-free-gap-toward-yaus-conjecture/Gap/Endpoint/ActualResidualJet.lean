module

public import Gap.Endpoint.WeakActivationEnergy
public import Gap.Endpoint.ResolventPhysicalLaplacian
public import Gap.Angular.WeakFirstJetLinear

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- The genuine second-marker residual is a bounded weak first jet.
Its actual shifted function has precisely the scalar charge of (P:26). -/
theorem actual_second_marker_residual_jet {n : ℕ} (hn : 0 < n)
    {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
    let y := (-δ) • F
    let e := roundH2Value F-w
    let de := roundH2Gradient F-dw
    VolumeHOne e de ∧ (∀ᵐ x ∂round n, |e x| ≤ 1) ∧
      (∀ᵐ x ∂round n, s*roundH2D n y x = ρ x*e x) := by
  let μ := round n
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
  let y := (-δ) • F
  let e := roundH2Value F-w
  let de := roundH2Gradient F-dw
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hAC' := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hWB : ∀ᵐ x ∂weighted ρ, W x ∈ Icc 0 1 := by
    filter_upwards [hW,hAC'.ae_le hwB] with x hx hy
    rw [hx]
    exact hy
  have hF : ∀ᵐ x ∂μ, roundH2Value F x ∈ Icc 0 1 :=
    (actual_resolvent_bounded_laplacian hn p h hs hδ W hWB).2.mono fun _ hx => hx.1
  have hFA : ∀ᵐ x ∂μ, |roundH2Value F x| ≤ 1 := hF.mono fun _ hx => by
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have he : VolumeHOne e de := by
    have hh := volumeHOne_add (roundDomain_volumeHOne_bounded F hFA) (volumeHOne_smul (-1) hw)
    refine volumeHOne_congr_ae hh (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change roundH2Value F x + (-1:ℝ)*w x = _
      simp [e,sub_eq_add_neg]
    · change roundH2Gradient F x+(-1:ℝ) • dw x = _
      simp [de,sub_eq_add_neg]
  have heB : ∀ᵐ x ∂μ, |e x| ≤ 1 := by
    filter_upwards [hF,hwB] with x hx hwx
    change |roundH2Value F x-w x| ≤ 1
    exact abs_le.mpr ⟨by linarith only [hx.1,hwx.2],by linarith only [hx.2,hwx.1]⟩
  refine ⟨he,heB,?_⟩
  have hX := (weak_activation_resolvent_energy hn p h hs hδ W hW hw).1
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hx : ∀ᵐ x ∂weighted ρ, weightedH2X p h.1.continuous s y x = weightedH2Value p F x-W x := by
    rw [show weightedH2X p h.1.continuous s y = weightedH2Value p F-W from hX]
    exact Lp.coeFn_sub _ _
  filter_upwards [hAC.ae_le hx,hAC.ae_le (p.volumeToWeighted_ae (roundH2Value F)),
    hAC.ae_le hW,weightedH2X_volume_charge p h s y] with x hx hF' hW' hD
  rw [← hD,hx,show weightedH2Value p F x=roundH2Value F x from hF',hW']
  rfl

end YauGap.Endpoint
