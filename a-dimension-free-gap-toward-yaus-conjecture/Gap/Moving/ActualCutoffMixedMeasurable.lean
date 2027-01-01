module

public import Gap.Moving.ActualCutoffMixedBudget
public import Gap.Angular.ActualSingleParetoW20

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2300000 in
/-- Joint Borel representative of the second, cutoff mixed term. -/
theorem actual_cutoff_mixed_measurable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) (hW : Charge W)
    (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F) :
    let τ := weighted ρ
    let χ t := sharpHighMovingCutoff s t (B.scale t)
    let dH t x := (1-χ t x) • obstacleWeightedGrad b B.p B.u x+W x • (-gradS (χ t) x)
    let J t := stressHeatPrimitiveGradient τ (W*F t) t (cutoffTime t)
    ∃ G : ℝ → ℝ, Measurable G ∧ ∀ t ∈ Ioc 0 T,
      G t = ∫ x,⟪dH t x,A x (J t x)⟫_ℝ ∂τ := by
  intro τ χ dH J
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  obtain ⟨U,dU,hU,hdU,hUE⟩ := actual_high_cutoff_borel hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu
  have hZ : Measurable (uncurry (fun t => W*F t)) := (hW.meas.comp measurable_snd).mul m.hm
  have hZint (t : ℝ) (ht : t ∈ Ioc 0 T) : Integrable (W*F t) τ := by
    have hf := hW.mul (m.bd _ ht).charge
    obtain ⟨D,hD⟩ := hf.bdd
    exact Integrable.of_bound hf.meas.aestronglyMeasurable D
      (pair.2.2.1.2.1.mono fun x hx => by simpa only [Real.norm_eq_abs] using hD x hx)
  obtain ⟨Q,hQ,hQE⟩ := moving_stress_primitive_gradient_borel hn pair hZ hZint
  have huM : ∀ᵐ (x : Amb n) ∂τ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with x h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  let dw := obstacleWeightedGrad b B.p B.u
  have hdw : AEMeasurable dw τ := (obstacleWeightedGrad_integrable B.p pair B.u (b := b) huM).aemeasurable
  let D := hdw.mk dw
  let V (p : ℝ × Amb n) := U p.1 p.2 • D p.2+W p.2 • dU p.1 p.2
  let P (p : ℝ × Amb n) := ⟪V p,A p.2 (Q p)⟫_ℝ
  have hV : Measurable V := (hU.smul (hdw.measurable_mk.comp measurable_snd)).add
    ((hW.meas.comp measurable_snd).smul hdU)
  have hAct : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hA : Measurable (fun p : ℝ × Amb n => A p.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hP : Measurable P := hV.inner (hAct.measurable.comp (hA.prodMk hQ))
  refine ⟨fun t => ∫ x,P (t,x) ∂τ,hP.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro t ht
  apply integral_congr_ae
  filter_upwards [pair.2.2.1.2.1,hdw.ae_eq_mk] with x hx hdx
  have hStrip : t ∈ Ioo 0 (ε^2/32) := ⟨ht.1,by linarith only [ht.1,(B.small ht).1]⟩
  have hU₀ : U t x = 1-χ t x := (hUE _ hStrip _ hx).1
  have hdU₀ : dU t x = -gradS (χ t) x := (hUE _ hStrip _ hx).2
  have hQ₀ : Q (t,x) = J t x := hQE _ ht x
  change dw x = D x at hdx
  unfold P V dH
  dsimp only [Prod.fst,Prod.snd]
  rw [hU₀,hdU₀,hQ₀,← hdx]
end YauGap.Moving
