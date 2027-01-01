module

public import Gap.Moving.ActualProfileMixedError
public import Gap.Moving.ActualWeightMixedBudget

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2500000 in
/-- Joint Borel representatives of the two signed errors in the first
mixed energy of (W20). The derivative of the quartic is its weak jet. -/
theorem actual_first_mixed_borel {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u)) :
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
    ∃ F G : ℝ × Amb n → ℝ, Measurable F ∧ Measurable G ∧
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂τ,
        F (t,x) = h (scalePrimitive B.scale t x/s)*
          ⟪A x (obstacleWeightedGrad b B.p B.u x),J t x⟫_ℝ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
        G (t,x) = movingProfilePrimitiveError A B.scale h s J t x) := by
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
  let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
  obtain ⟨P,hP,hPE⟩ := actual_primitive_value_gradient_measurable hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU
  obtain ⟨Q,hQ,hQE⟩ := actual_retained_primitive_borel B hW hWL
  have huM : ∀ᵐ (x : Amb n) ∂τ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with x h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  let dw := obstacleWeightedGrad b B.p B.u
  have hdw : AEMeasurable dw τ := (obstacleWeightedGrad_integrable B.p pair B.u (b := b) huM).aemeasurable
  let D := hdw.mk dw
  let z (p : ℝ × Amb n) := (P p).1/s
  let d (p : ℝ × Amb n) := (P p).2
  let V (p : ℝ × Amb n) := A p.2 (d p)
  let U (p : ℝ × Amb n) := A p.2 (D p.2)
  have hz : Measurable z := hP.fst.div_const s
  have hd : Measurable d := hP.snd
  have hAct : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hA : Measurable (fun p : ℝ × Amb n => A p.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hV : Measurable V := hAct.measurable.comp (hA.prodMk hd)
  have hU : Measurable U := hAct.measurable.comp (hA.prodMk (hdw.measurable_mk.comp measurable_snd))
  have hh : Continuous h := (movingCentralProfile_smooth _ _ _ _).continuous
  let F p := h (z p)*⟪U p,Q p⟫_ℝ
  let G p := (deriv h (z p)/s)*(⟪V p,Q p⟫_ℝ-⟪V p,d p⟫_ℝ)
  refine ⟨F,G,(hh.measurable.comp hz).mul (hU.inner hQ),
    (((measurable_deriv h).comp hz).div_const s).mul ((hV.inner hQ).sub (hV.inner hd)),?_,?_⟩
  · intro t ht
    filter_upwards [pair.2.2.1.2.1,hdw.ae_eq_mk] with x hx hdx
    change dw x = D x at hdx
    unfold F z U
    rw [hPE _ ht x hx,hQE _ ht x,← hdx]
    rfl
  · intro t ht x hx
    unfold G z V d movingProfilePrimitiveError
    rw [hPE _ ht x hx,hQE _ ht x]
    rfl
end YauGap.Moving
