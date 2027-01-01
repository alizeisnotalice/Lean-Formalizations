module
public import R604.HelperAugmentedCurveComparisonClass
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_augmented_conflict_general_curve_difference_bound_class (n s q d₁ d₂ K₁ K₂:ℕ):
    ∃N L P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ L M→∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily (n+1) s q d₂ K₂ α v u)
      (hΨF:F.Ψ=Ψ)(hΨG:G.Ψ=Ψ)
      (E:Finset α){D₀ D₁:ℕ}(y:α→Ambient 1)
      {U₀ U₁:Set (Ambient 1)}{V₀:Ambient 1→Fin (d₁+q)→Ambient (n+1)}{V₁:Ambient 1→Fin (d₂+q)→Ambient (n+1)}
      (hCarrier0:GroupCarrier D₀ 1 U₀ V₀)(hCarrier1:GroupCarrier D₁ 1 U₁ V₁)
      (hy:∀z∈E,y z∈U₀∧y z∈U₁∧V₀ (y z)=Fin.addCases (F.w z) (F.signAt z)∧V₁ (y z)=Fin.addCases (G.w z) (G.signAt z))
      (f:AmbientL2 (n+1))(S:Set (Ambient (n+1)))(hS:MeasurableSet S)
      (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S),
      (∫⁻x,(augmentedComparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal (max F.B G.B))^N*
          ((((curveGroupCoverBudgetPoly (n+1) (d₁+q)).eval D₀:ℕ):ℝ≥0∞)+(((curveGroupCoverBudgetPoly (n+1) (d₂+q)).eval D₁:ℕ):ℝ≥0∞))*(ENNReal.ofReal (Real.log (2+E.card)))^2*
          ENNReal.ofReal ‖actualFrequencyProjection (n+1) S hS f‖^2:=by
  obtain ⟨N₁,L₁,P₁,C₁,hC₁,H₁⟩:=actual_augmented_comparison_curve_bound_class n s q d₁ K₁
  obtain ⟨N₂,L₂,P₂,C₂,hC₂,H₂⟩:=actual_augmented_comparison_curve_bound_class n s q d₂ K₂
  let C:ℝ≥0∞:=2*(C₁+C₂)
  let N:=max N₁ N₂
  refine ⟨N,max L₁ L₂,max P₁ P₂,C,by unfold C;finiteness,?_⟩
  intro Ψ M hM hMD α v u F G hΨF hΨG E D₀ D₁ y U₀ U₁ V₀ V₁ hCarrier0 hCarrier1 hy f S hS hF hG
  have hD1:jointPsiDerivativeClass Ψ L₁ M:=fun j hj y=>hMD j (hj.trans (le_max_left _ _)) y
  have hD2:jointPsiDerivativeClass Ψ L₂ M:=fun j hj y=>hMD j (hj.trans (le_max_right _ _)) y
  let A:=ENNReal.ofReal (M+1)
  have hA:1≤A:=by simpa [A] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  have hA1:A^P₁≤A^(max P₁ P₂):=pow_le_pow_right' hA (le_max_left _ _)
  have hA2:A^P₂≤A^(max P₁ P₂):=pow_le_pow_right' hA (le_max_right _ _)
  let h:=actualFrequencyProjection (n+1) S hS f
  let B:=ENNReal.ofReal (max F.B G.B)
  have hB:1≤B:=by simpa [B] using ENNReal.ofReal_le_ofReal (F.hB.trans (le_max_left _ _))
  have hP₁:(ENNReal.ofReal F.B)^N₁≤B^N:=
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_left F.B G.B)) _).trans (pow_le_pow_right' hB (le_max_left _ _))
  have hP₂:(ENNReal.ofReal G.B)^N₂≤B^N:=
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right F.B G.B)) _).trans (pow_le_pow_right' hB (le_max_right _ _))
  have hPt:∀ᵐx:Ambient (n+1)∂volume,(augmentedComparisonDifferenceMax F G E f x)^2≤2*((F.maxRat E h x)^2+(G.maxRat E h x)^2):=by
    filter_upwards [augmentedComparisonDifferenceMax_le F G E h] with x hx
    rw [augmentedComparisonDifferenceMax_shared F G E f S hS hF hG (hΨF.trans hΨG.symm) x]
    exact (pow_le_pow_left' hx 2).trans (ennreal_add_sq_le _ _)
  apply (lintegral_mono_ae hPt).trans
  have hMeas:Measurable (fun x=>(F.maxRat E h x)^2+(G.maxRat E h x)^2):=
    ((F.maxRat_measurable E h).pow_const 2).add ((G.maxRat_measurable E h).pow_const 2)
  rw [lintegral_const_mul _ hMeas,lintegral_add_left ((F.maxRat_measurable E h).pow_const 2)]
  apply (mul_le_mul' le_rfl (add_le_add (H₁ Ψ M hM hD1 F hΨF E y hCarrier0 (fun z hz=>⟨(hy z hz).1,(hy z hz).2.2.1⟩) h)
    (H₂ Ψ M hM hD2 G hΨG E y hCarrier1 (fun z hz=>⟨(hy z hz).2.1,(hy z hz).2.2.2⟩) h))).trans
  let Q₀:ℝ≥0∞:=(((curveGroupCoverBudgetPoly (n+1) (d₁+q)).eval D₀:ℕ):ℝ≥0∞)
  let Q₁:ℝ≥0∞:=(((curveGroupCoverBudgetPoly (n+1) (d₂+q)).eval D₁:ℕ):ℝ≥0∞)
  let L:ℝ≥0∞:=(ENNReal.ofReal (Real.log (2+E.card)))^2
  let V:ℝ≥0∞:=ENNReal.ofReal ‖h‖^2
  change 2*(C₁*A^P₁*(ENNReal.ofReal F.B)^N₁*Q₀*L*V+C₂*A^P₂*(ENNReal.ofReal G.B)^N₂*Q₁*L*V)≤C*A^(max P₁ P₂)*B^N*(Q₀+Q₁)*L*V
  apply (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (show C₁≤C₁+C₂ from le_self_add) hA1) hP₁) le_rfl) le_rfl) le_rfl)
    (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (show C₂≤C₁+C₂ from le_add_self) hA2) hP₂) le_rfl) le_rfl) le_rfl))).trans_eq
  unfold C
  ring

end
end R604
