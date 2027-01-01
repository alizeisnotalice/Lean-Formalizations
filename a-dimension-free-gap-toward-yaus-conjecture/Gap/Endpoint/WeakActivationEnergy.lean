module

public import Gap.Endpoint.ClosedJetEnergy

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Limit InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The marker energy and its corrected error extend to the closed
physical first-jet graph. The error in the corrected quantities is
the charge of the original shifted graph element, even when the input
activation has an integrable weak Laplacian of order L¹. -/
theorem weak_activation_resolvent_energy (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (W : Lp ℝ 2 (weighted ρ)) {w : Amb n → ℝ} {dw : Amb n → Amb n}
    (hW : W =ᵐ[weighted ρ] w) (hw : VolumeHOne w dw) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
    let V := weightedH2Value p
    let G := roundH2Gradient
    let E := physicalJetEnergy ρ A h.1.continuous h.2.1.continuous
    let ef := V F-W
    let X := weightedH2X p h.1.continuous s
    let q := (-δ) • F
    let Z := roundGraphCorrectedTensor A h.2.1.continuous s
    let N := roundGraphNormalDefect A h.2.1.continuous s
    X q = ef ∧ ‖V F‖^2 ≤ ‖W‖^2 ∧
      ‖G F‖^2 ≤ ∫ x, ‖dw x‖^2 ∂round n ∧
      E (G F) ≤ ∫ x, ⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ ∧
      ‖ef‖^2 ≤ δ*s/4*(∫ x, ‖dw x‖^2 ∂round n) ∧
      ‖ef‖^2 + s⁻¹*(‖Z q‖^2+‖N q‖^2) ≤
        δ*(s/4*(∫ x, ‖dw x‖^2 ∂round n)+ ∫ x, ⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ) := by
  let R := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm
  let F := R W
  let V := weightedH2Value p
  let G := roundH2Gradient (n := n)
  let E := physicalJetEnergy ρ A h.1.continuous h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s
  let N := roundGraphNormalDefect A h.2.1.continuous s
  let e := V F-W
  let q := (-δ) • F
  obtain ⟨hwv,hwd,f,hf,hval,hgrad⟩ := hw
  let a := hwv.toLp w
  let b := hwd.toLp dw
  let v (j : ℕ) := smoothRoundH2 (round n) (round_support n) (f j) (hf j)
  let F₀ j := R (V (v j))
  let e₀ j := V (F₀ j)-V (v j)
  let q₀ j := (-δ) • F₀ j
  have hMap : p.volumeToWeighted a = W := by
    apply Lp.ext
    have ha : a =ᵐ[weighted ρ] w :=
      (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le hwv.coeFn_toLp
    exact (p.volumeToWeighted_ae a).trans (ha.trans hW.symm)
  have hVval : Tendsto (fun j => roundH2Value (v j)) atTop (𝓝 a) := by
    let hF (j : ℕ) := memLp_roundSupport (round_support n) (hf j).continuous
    have h := tendsto_toLp_of_norm_sq_difference hF hwv (by simpa only [Real.norm_eq_abs,sq_abs] using hval)
    exact h
  have hWv : Tendsto (fun j => V (v j)) atTop (𝓝 W) := by
    rw [← hMap]
    exact (p.volumeToWeighted.continuous.tendsto a).comp hVval
  have hGG : Tendsto (fun j => G (v j)) atTop (𝓝 b) := by
    let hF j := memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
    exact tendsto_toLp_of_norm_sq_difference hF hwd hgrad
  have hFF : Tendsto F₀ atTop (𝓝 F) := (R.continuous.tendsto W).comp hWv
  have hVF : Tendsto (fun j => V (F₀ j)) atTop (𝓝 (V F)) := (V.continuous.tendsto _).comp hFF
  have hGF : Tendsto (fun j => G (F₀ j)) atTop (𝓝 (G F)) := (G.continuous.tendsto _).comp hFF
  have he : Tendsto e₀ atTop (𝓝 e) := hVF.sub hWv
  have hq : Tendsto q₀ atTop (𝓝 q) := hFF.const_smul (-δ)
  have hXq : Tendsto (fun j => X (q₀ j)) atTop (𝓝 (X q)) := (X.continuous.tendsto _).comp hq
  have hB (j : ℕ) :=
    secondMarkerGraph_bounds hn p h hs hδ (v j)
  have hCorrected (j : ℕ) :=
    secondMarkerGraph_corrected_cost hn p h hs hδ (v j)
  have hXeq : X q = e := by
    apply tendsto_nhds_unique hXq
    apply he.congr
    intro j
    calc
      e₀ j = V (F₀ j-v j) := (map_sub V _ _).symm
      _ = X (q₀ j) := (hB j).1.symm
  have hMass : ‖V F‖^2 ≤ ‖W‖^2 := le_of_tendsto_of_tendsto (hVF.norm.pow 2) (hWv.norm.pow 2)
    (Eventually.of_forall fun j => (hB j).2.1)
  have hGrad : ‖G F‖^2 ≤ ‖b‖^2 := le_of_tendsto_of_tendsto (hGF.norm.pow 2) (hGG.norm.pow 2)
    (Eventually.of_forall fun j => (hB j).2.2.1)
  have hEcont := physicalJetEnergy_continuous h.1.continuous h.2.1.continuous
  have hEL := (hEcont.tendsto (G F)).comp hGF
  have hER := (hEcont.tendsto b).comp hGG
  have hEnergy : E (G F) ≤ E b := by
    apply le_of_tendsto_of_tendsto hEL hER
    apply Eventually.of_forall
    intro j
    change physicalJetEnergy ρ A h.1.continuous h.2.1.continuous (G (F₀ j)) ≤
      physicalJetEnergy ρ A h.1.continuous h.2.1.continuous (G (v j))
    rw [physicalJetEnergy_graph_eq hn p h,physicalJetEnergy_graph_eq hn p h]
    exact (hB j).2.2.2.1
  have hError : ‖e‖^2 ≤ δ*s/4*‖b‖^2 := by
    apply le_of_tendsto_of_tendsto (he.norm.pow 2) ((hGG.norm.pow 2).const_mul (δ*s/4))
    apply Eventually.of_forall
    intro j
    change ‖V (F₀ j)-V (v j)‖^2 ≤ _
    rw [← map_sub]
    exact (hB j).2.2.2.2.1
  have hZ := ((Z.continuous.tendsto q).comp hq).norm.pow 2
  have hN := ((N.continuous.tendsto q).comp hq).norm.pow 2
  have hDef : ‖e‖^2+s⁻¹*(‖Z q‖^2+‖N q‖^2) ≤ δ*(s/4*‖b‖^2+E b) := by
    apply le_of_tendsto_of_tendsto ((he.norm.pow 2).add ((hZ.add hN).const_mul s⁻¹))
      ((((hGG.norm.pow 2).const_mul (s/4)).add hER).const_mul δ)
    apply Eventually.of_forall
    intro j
    change ‖V (F₀ j)-V (v j)‖^2+s⁻¹*(‖Z (q₀ j)‖^2+‖N (q₀ j)‖^2) ≤
      δ*(s/4*‖G (v j)‖^2+physicalJetEnergy ρ A h.1.continuous h.2.1.continuous (G (v j)))
    rw [← map_sub,physicalJetEnergy_graph_eq hn p h]
    exact hCorrected j
  have hNorm : ‖b‖^2 = ∫ x, ‖dw x‖^2 ∂round n := norm_sq_toLp hwd
  have hE : E b = ∫ x, ⟪A x (dw x),dw x⟫_ℝ ∂weighted ρ := by
    change physicalJetEnergy ρ A h.1.continuous h.2.1.continuous b = _
    rw [physicalJetEnergy_eq_integral,weighted_integral_eq_mul h]
    apply integral_congr_ae
    filter_upwards [hwd.coeFn_toLp] with x hx
    change ρ x*⟪A x (b x),b x⟫_ℝ = _
    rw [hx]
  rw [hNorm] at hGrad hError hDef
  rw [hE] at hEnergy hDef
  exact ⟨hXeq,hMass,hGrad,hEnergy,hError,hDef⟩

end YauGap.Endpoint
