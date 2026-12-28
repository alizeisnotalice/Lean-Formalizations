module
public import R564R566.DivergentCarryCorner
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
open Set Filter Topology Function MeasureTheory Finset
namespace PTZ.R564R566

/-- Full three-functions to a single jointly ergodic binary event, with all actual correlations. -/
theorem exists_ergodic_divergent_residue (ν:ProbabilityMeasure PhaseSymbolSpace)
    (hInv:∀ h,MeasurePreserving (planeShift h) (ν:Measure PhaseSymbolSpace) ν)
    (r:ℕ → ℕ)
    (hDiv:¬∃ L:ℂ,Tendsto (fun N:ℕ=>(∑ j∈range N,∫ ω,phaseTestAt (r j:ℤ) ω ∂(ν:Measure PhaseSymbolSpace))/(N:ℂ)) atTop (𝓝 L)) :
    ∃ η:ProbabilityMeasure EventSymbolSpace,(∀ h,MeasurePreserving (planeShift h) (η:Measure EventSymbolSpace) η) ∧
      JointErgodic η ∧ 0<(η:Measure EventSymbolSpace).real originEvent ∧
      ¬∃ L:ℝ,Tendsto (actualCornerAverage (fun j=>3*r j+1) η) atTop (𝓝 L) := by
  have h0 : Measurable phaseOrigin₀ :=
    (circleCharacter_continuous.comp (((continuous_apply _).fst.neg).sub ((continuous_apply _).snd))).measurable
  have h1 : Measurable phaseOrigin₁ := (circleCharacter_continuous.comp (continuous_apply _).fst).measurable
  have h2 : Measurable phaseOrigin₂ := (circleCharacter_continuous.comp (continuous_apply _).snd).measurable
  have hb0 : ∀ x,‖phaseOrigin₀ x‖≤1 := fun x=>by simp [phaseOrigin₀,circleCharacter_norm]
  have hb1 : ∀ x,‖phaseOrigin₁ x‖≤1 := fun x=>by simp [phaseOrigin₁,circleCharacter_norm]
  have hb2 : ∀ x,‖phaseOrigin₂ x‖≤1 := fun x=>by simp [phaseOrigin₂,circleCharacter_norm]
  obtain ⟨A,B,C,hA,hB,hC,hD⟩:=exists_three_divergent_events (ν:Measure PhaseSymbolSpace)
    (fun n=>planeShift (n,0)) (fun n=>planeShift (0,n)) r (fun n=>hInv (n,0)) (fun n=>hInv (0,n))
    phaseOrigin₀ phaseOrigin₁ phaseOrigin₂ h0 h1 h2 hb0 hb1 hb2 hDiv
  exact exists_ergodic_divergent_carry A B C planeShift (ν:Measure PhaseSymbolSpace) hInv
    planeShift_zero planeShift_add hA hB hC r hD

end PTZ.R564R566
