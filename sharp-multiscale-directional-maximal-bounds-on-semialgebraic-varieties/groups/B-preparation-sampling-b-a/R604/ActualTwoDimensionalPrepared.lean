module
public import R604.ActualTwoDimensionalInitial

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Actual comparison sequence for the original two-dimensional
argument. The fields specify the geometric group decomposition,
concrete bad-frequency sets, prepared curves and their measured
conflict counts, not operator bounds. The general semialgebraic
preparation/geometry producer is a separate obligation. -/
structure TwoDimensionalPrepared {Ω α β γ:Type*}[MeasurableSpace Ω][DecidableEq β][DecidableEq γ]
    (μ:Measure Ω){n s d K:ℕ}{v:α→Fin s→Ambient (n+1)}
    (E:Finset α)(f:AmbientL2 (n+1))(J:ℕ) where
  F:Ω→ℕ→ActualComparisonFamily (n+1) s d K α v
  B:ℝ
  hB:1≤B
  Bnd:∀ᵐω∂μ,∀j≤J,(F ω j).B≤B
  g:Ω→ℕ→α→β
  c:Ω→ℕ→β→γ
  curves:∀ω j a,PreparedCurveLabels (n+1) d α (comparisonGroup (g ω j) E a) (F ω j).w
  nextCurves:∀ω j a,PreparedCurveLabels (n+1) d α (comparisonGroup (g ω j) E a) (F ω (j+1)).w
  S:Ω→ℕ→γ→Set (Ambient (n+1))
  hS:∀ω j a,MeasurableSet (S ω j a)
  p:Ω→ℕ→γ→ℝ≥0∞
  hProb:∀ω j a,actualSpectralProbability f (S ω j a)≤p ω j a
  oldBad:∀ᵐω∂μ,∀j<J,∀z∈E,(F ω j).bad z⊆S ω j (c ω j (g ω j z))
  newBad:∀ᵐω∂μ,∀j<J,∀z∈E,(F ω (j+1)).bad z⊆S ω j (c ω j (g ω j z))
  C:Ω→ℕ→Finset γ
  segments:Ω→ℕ→γ→ℕ
  A₀:ℝ≥0∞
  hA₀:A₀≠⊤
  hInit:∀ᵐω∂μ,((E.image (g ω 0)).card:ℝ≥0∞)≤A₀
  K₀:ℕ
  hMaps:∀ω j,∀a∈E.image (g ω j),c ω j a∈C ω j
  hCount:∀ω j,∀a∈C ω j,(comparisonGroup (c ω j) (E.image (g ω j)) a).card≤K₀*segments ω j a
  A₁:ℝ≥0∞
  hA₁:A₁≠⊤
  momentMeas:∀j<J,AEMeasurable (fun ω=>∑a∈C ω j,(segments ω j a:ℝ≥0∞)*(p ω j a)^(4/3:ℝ)) μ
  hMoment:∀j<J,(∫⁻ω,∑a∈C ω j,(segments ω j a:ℝ≥0∞)*(p ω j a)^(4/3:ℝ)∂μ)
    ≤A₁*((2^j:ℕ):ℝ≥0∞)^(2/3:ℝ)
  groupMeas:∀j<J,AEMeasurable (fun ω=>∑a∈E.image (g ω j),p ω j (c ω j a)*
    (ENNReal.ofReal (Real.log (2+(comparisonGroup (g ω j) E a).card)))^2) μ
  termMeas:AEMeasurable (fun ω=>∑z∈E,ENNReal.ofReal ‖(F ω J).proj z f‖^2) μ
  hTerm:(∫⁻ω,∑z∈E,ENNReal.ofReal ‖(F ω J).proj z f‖^2∂μ)≤
      ENNReal.ofReal ((E.card:ℝ)/(2:ℝ)^J)*ENNReal.ofReal ‖f‖^2

theorem twoDimensional_group_nonempty {α β:Type*}[DecidableEq β](g:α→β)(E:Finset α)(a:β)
    (ha:a∈E.image g):1≤(comparisonGroup g E a).card:=by
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
  exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩

theorem TwoDimensionalPrepared.expected_group {Ω α β γ:Type*}[MeasurableSpace Ω][DecidableEq β][DecidableEq γ]
    {μ:Measure Ω}[IsProbabilityMeasure μ]{n s d K:ℕ}{v:α→Fin s→Ambient (n+1)}
    {E:Finset α}{f:AmbientL2 (n+1)}{J:ℕ}(P:TwoDimensionalPrepared (β:=β) (γ:=γ) (s:=s) (d:=d) (K:=K) (v:=v) μ E f J)(j:ℕ)(hj:j<J):
    (∫⁻ω,∑a∈E.image (P.g ω j),P.p ω j (P.c ω j a)*
       (ENNReal.ofReal (Real.log (2+(comparisonGroup (P.g ω j) E a).card)))^2∂μ)≤
         192*((P.K₀:ℝ≥0∞)*P.A₁)^(3/4:ℝ)*(E.card:ℝ≥0∞)^(1/4:ℝ)*((2^j:ℕ):ℝ≥0∞)^(1/2:ℝ):=
    actual_conflict_expected_group_cost μ (fun ω=>E.image (P.g ω j)) (fun ω=>P.C ω j)
      (fun ω=>P.c ω j) (fun ω=>P.p ω j) (fun ω=>P.segments ω j)
      (fun ω a=>(comparisonGroup (P.g ω j) E a).card) P.K₀ E.card (2^j) P.A₁ P.hA₁
      (fun ω=>P.hMaps ω j) (fun ω=>P.hCount ω j)
      (fun ω a ha=>twoDimensional_group_nonempty (P.g ω j) E a ha)
      (fun ω=>(comparisonGroup_card_sum (P.g ω j) E).le) (P.momentMeas j hj) (P.hMoment j hj)

end
end R604
