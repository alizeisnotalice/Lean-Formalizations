module

public import Gap.Moving.ActualPrimitiveMixedBorel
public import Gap.Angular.ActualSingleParetoW20

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2200000 in
/-- Exact splitting of the first weak mixed pairing of (W20) into its
signed time derivative and the two absolute-error terms. -/
theorem physical_first_mixed_split {n : ℕ} {ρ W F : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) {t : ℝ}
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hF : ∀ x, ‖x‖ = Real.sqrt n →
      F x = actualCentralProfile c C (scalePrimitive B.scale t x/s)) :
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let χ := sharpHighMovingCutoff s t (B.scale t)
    let dW := obstacleWeightedGrad b B.p B.u
    let H := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    let J t x := stressHeatPrimitiveGradient τ (W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t))
      t (cutoffTime t) x
    let V x := scalePrimitive B.scale t x/s
    let dV x := scalePrimitiveGradient B.scale t x
    let Z x := h (V x)*⟪A x (dW x),J t x⟫_ℝ
    let E x := movingProfilePrimitiveError A B.scale h s J t x
    let D x := (deriv h (V x)/s)*⟪A x (dV x),dV x⟫_ℝ
    Integrable Z τ → Integrable E B.law → Integrable D B.law →
      (∫ x,⟪F x • dW x+W x • actualProfileGradient c C s B.scale t x,
        A x (stressHeatPrimitiveGradient τ (fun y => (1-χ y)*W y) t (cutoffTime t) x)⟫_ℝ ∂τ) =
      (∫ x,D x ∂B.law)+(∫ x,Z x ∂τ)+(∫ x,E x ∂B.law) := by
  intro τ W₀ h χ dW H J V dV Z E D hZ hE hD
  have hLaw : B.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) :=
    (withDensity_congr_ae (hWL.mono fun x hx => congrArg ENNReal.ofReal hx)).symm
  have hHW : (fun y => (1-χ y)*W y) =ᵐ[τ] H :=
    hWL.mono fun x hx => by
      change (1-χ x)*W x = W₀ x-χ x*W₀ x
      rw [hx]
      change (1-χ x)*W₀ x = W₀ x-χ x*W₀ x
      ring
  have hA : ∀ᵐ x ∂τ, (ENNReal.ofReal (W x)).toReal = W x :=
    pair.2.2.1.2.1.mono fun x hx => ENNReal.toReal_ofReal (hW.pos _ hx)
  have hi (G : Amb n → ℝ) (hGi : Integrable G B.law) :
      Integrable (fun x => W x*G x) τ := by
    rw [hLaw,integrable_withDensity_iff_integrable_smul' hW.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hGi
    exact hGi.congr (hA.mono fun x hx => by change (ENNReal.ofReal (W x)).toReal*G x = _; rw [hx])
  have hI (G : Amb n → ℝ) :
      (∫ x,G x ∂B.law) = ∫ x,W x*G x ∂τ := by
    rw [hLaw,integral_withDensity_eq_integral_toReal_smul hW.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hA.mono fun x hx => by change (ENNReal.ofReal (W x)).toReal*G x = _; rw [hx])
  have hSplit :
      (∫ x,⟪F x • dW x+W x • actualProfileGradient c C s B.scale t x,
          A x (stressHeatPrimitiveGradient τ (fun y => (1-χ y)*W y) t (cutoffTime t) x)⟫_ℝ ∂τ) =
        ∫ x,Z x+W x*D x+W x*E x ∂τ := by
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hJ : stressHeatPrimitiveGradient τ (fun y => (1-χ y)*W y) t (cutoffTime t) x = J t x :=
      stressHeatPrimitiveGradient_congr hHW _ _ _
    have hF₀ : F x = h (V x) := hF x hx
    have hS (a : Amb n) : ⟪a,A x (J t x)⟫_ℝ = ⟪A x a,J t x⟫_ℝ :=
      ((pair.2.2.2 x hx).2.1.2.1 a (J t x)).symm
    change ⟪F x • dW x+W x • actualProfileGradient c C s B.scale t x,
      A x (stressHeatPrimitiveGradient τ (fun y => (1-χ y)*W y) t (cutoffTime t) x)⟫_ℝ = _
    rw [hJ,hF₀,inner_add_left,real_inner_smul_left,real_inner_smul_left,hS]
    change h (V x)*⟪A x (dW x),J t x⟫_ℝ +
      W x*⟪deriv h (V x) • (s⁻¹ • dV x),A x (J t x)⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_smul_left,hS]
    change h (V x)*⟪A x (dW x),J t x⟫_ℝ+W x*(deriv h (V x)*(s⁻¹*⟪A x (dV x),J t x⟫_ℝ)) =
      h (V x)*⟪A x (dW x),J t x⟫_ℝ + W x*((deriv h (V x)/s)*⟪A x (dV x),dV x⟫_ℝ) +
        W x*((deriv h (V x)/s)*(⟪A x (dV x),J t x⟫_ℝ-⟪A x (dV x),dV x⟫_ℝ))
    ring
  have hZI : Integrable (fun x => Z x+W x*D x) τ := hZ.add (hi D hD)
  rw [hSplit,integral_add hZI (hi E hE),integral_add hZ (hi D hD),← hI D,← hI E]
  ring
end YauGap.Moving
