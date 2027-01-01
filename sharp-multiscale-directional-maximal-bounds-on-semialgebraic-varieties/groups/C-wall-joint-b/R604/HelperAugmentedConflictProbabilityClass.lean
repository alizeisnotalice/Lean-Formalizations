module
public import R604.HelperAugmentedConflictCurveClass
public import R604.ActualConflictGroupDifferenceBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actual_augmented_conflict_general_curve_difference_probability_class (n s q d₁ d₂ K₁ K₂:ℕ):
    ∃N L P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ L M→∀{α:Type*}{v:α→Fin s→Ambient (n+1)}{u:α→Fin q→Ambient (n+1)}
      (F:ActualAugmentedComparisonFamily (n+1) s q d₁ K₁ α v u)(G:ActualAugmentedComparisonFamily (n+1) s q d₂ K₂ α v u)
      (hΨF:F.Ψ=Ψ)(hΨG:G.Ψ=Ψ)(E:Finset α){D₀ D₁:ℕ}(y:α→Ambient 1)
      {U₀ U₁:Set (Ambient 1)}{V₀:Ambient 1→Fin (d₁+q)→Ambient (n+1)}{V₁:Ambient 1→Fin (d₂+q)→Ambient (n+1)}
      (hCarrier0:GroupCarrier D₀ 1 U₀ V₀)(hCarrier1:GroupCarrier D₁ 1 U₁ V₁)
      (hy:∀z∈E,y z∈U₀∧y z∈U₁∧V₀ (y z)=Fin.addCases (F.w z) (F.signAt z)∧V₁ (y z)=Fin.addCases (G.w z) (G.signAt z))
      (f:AmbientL2 (n+1))(hf:f≠0)(S:Set (Ambient (n+1)))(hS:MeasurableSet S)
      (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S),
      (∫⁻x,(augmentedComparisonDifferenceMax F G E f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal (max F.B G.B))^N*
          ((((curveGroupCoverBudgetPoly (n+1) (d₁+q)).eval D₀:ℕ):ℝ≥0∞)+(((curveGroupCoverBudgetPoly (n+1) (d₂+q)).eval D₁:ℕ):ℝ≥0∞))*(ENNReal.ofReal (Real.log (2+E.card)))^2*
          actualSpectralProbability f S*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,L,P,C,hC,H⟩:=actual_augmented_conflict_general_curve_difference_bound_class n s q d₁ d₂ K₁ K₂
  refine ⟨N,L,P,C,hC,?_⟩
  intro Ψ M hM hMD α v u F G hΨF hΨG E D₀ D₁ y U₀ U₁ V₀ V₁ hCarrier0 hCarrier1 hy f hf S hS hF hG
  apply (H Ψ M hM hMD F G hΨF hΨG E y hCarrier0 hCarrier1 hy f S hS hF hG).trans_eq
  rw [actualSpectralProbability_projection_energy f hf S hS]
  ac_rfl

end
end R604
