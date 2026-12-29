module
public import R532.CubicStoppingSmallScaling

@[expose] public section
namespace R532
open Set Filter Finset MeasureTheory FourierTransform
open scoped Topology Classical BigOperators SchwartzMap FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem cubic_stop_small_stage {α γ κ:ℝ}(hα:0<α)(hα1:α<1)
    (hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x)
    (hSeries:¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*γ)*(Real.log ((j+2:ℕ):ℝ))^(-2*κ))):
    glideInputHypothesis (cubicDivergenceInputs α γ κ) α 1:=by
  intro a B η eps ha ha' hB hη heps k
  obtain ⟨D,hD,N₀,hN₀,C,hC,hTerminal⟩:=actual_cubic_physical_terminal hα hα1 ha hB hη hW
  have hMass:Tendsto (cubicPhysicalMass γ κ N₀ D) atTop atTop:=cubicTable_coeff_diverges hN₀ hD γ κ hSeries
  let L:=max 1 ((6*C/eps)^2)
  obtain ⟨n,hMassN,hn⟩:=((hMass.eventually_ge_atTop L).and (eventually_gt_atTop (0:ℕ))).exists
  let H:=cubicPhysicalMass γ κ N₀ D n
  have hH1:1≤H:=(le_max_left _ _).trans hMassN
  have hH:0<H:=by linarith
  have hSmall:3/H*(C*(1+Real.sqrt H))≤eps:=cubic_small_scale_numeric hC heps hH1 ((le_max_right _ _).trans hMassN)
  obtain ⟨f,T,E,hReal,hMeas,hRaw,hW2,hWInf,hSpec,hTime,hLarge,hLocal⟩:=hTerminal n hn
  obtain ⟨g,hg,hgRaw,hgW,hgObs⟩:=cubic_scaled_stage hH hSmall hReal hRaw hW2 hWInf hLarge
  exact ⟨⟨g,T,E⟩,hg,hMeas,hgRaw,(fun j hj=>hgW j),hTime,hgObs,(fun l r hl hr=>by simpa using hLocal l r hl hr)⟩

theorem actual_cubic_endpoint_divergence {α γ κ:ℝ}(hα:0<α)(hα1:α<1)
    (hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x)
    (hSeries:¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*γ)*(Real.log ((j+2:ℕ):ℝ))^(-2*κ))):
    ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g₂:Lp ℂ 2 (volume:Measure ℝ),∃gInf:Lp ℂ ⊤ (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(g₂:TemperedDistribution ℝ ℂ) ∧
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(gInf:TemperedDistribution ℝ ℂ)) ∧
      ∀ᵐ x∂volume,GlideDiverges α f x:=by
  obtain ⟨f,hReal,hWgt,hDiv⟩:=actual_gliding_paper_weights cubicDivergenceExponents cubicDivergenceExponents_ge
    (α/6) 0 γ κ α 1 (cubic_stop_small_stage hα hα1 hW hSeries) (by norm_num) le_rfl
  obtain ⟨g₂,h₂⟩:=hWgt 0
  obtain ⟨gInf,hInf⟩:=hWgt 1
  exact ⟨f,hReal,⟨g₂,gInf,h₂,hInf⟩,hDiv⟩

end
end R532
