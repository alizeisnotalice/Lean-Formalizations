module
public import R532.Gliding.MainSingularCriticalFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def mainPaperWeight (s γ κ τ:ℝ)(f:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ κ τ) f

theorem mainPaperSymbol_add (s γ κ τ s' γ' κ' τ' η:ℝ):
    glidePaperSymbol s γ κ τ η*glidePaperSymbol s' γ' κ' τ' η=
      glidePaperSymbol (s+s') (γ+γ') (κ+κ') (τ+τ') η:=by
  unfold glidePaperSymbol actualLogWeight
  rw [←Complex.ofReal_mul]
  norm_cast
  have hJ:=zero_lt_one.trans_le (actualJapanese_ge_one (2*Real.pi*η))
  have h₁:=actualLogLevel_pos 1 (2*Real.pi*η)
  have h₂:=actualLogLevel_pos 2 (2*Real.pi*η)
  have h₃:=actualLogLevel_pos 3 (2*Real.pi*η)
  rw [Real.rpow_add hJ,Real.rpow_add h₁,Real.rpow_add h₂,Real.rpow_add h₃]
  ring

theorem mainPaperWeight_add (s γ κ τ s' γ' κ' τ':ℝ)(f:GlideSchwartz):
    mainPaperWeight s γ κ τ (mainPaperWeight s' γ' κ' τ' f)=mainPaperWeight (s+s') (γ+γ') (κ+κ') (τ+τ') f:=by
  unfold mainPaperWeight
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have H:glidePaperSymbol s γ κ τ * glidePaperSymbol s' γ' κ' τ'=glidePaperSymbol (s+s') (γ+γ') (κ+κ') (τ+τ'):=by
    funext η
    exact mainPaperSymbol_add s γ κ τ s' γ' κ' τ' η
  rw [H]

theorem mainPaperWeight_zero (f:GlideSchwartz):mainPaperWeight 0 0 0 0 f=f:=by
  unfold mainPaperWeight
  have H:glidePaperSymbol 0 0 0 0=fun _=>1:=by funext η;simp [glidePaperSymbol,actualLogWeight]
  rw [H]
  simp

theorem mainPaperInverse_symbol (s γ κ τ η:ℝ):glidePaperSymbol (-s) (-γ) (-κ) (-τ) η=
    ((actualJapanese (2*Real.pi*η)^(-s)/actualLogWeight γ κ τ (2*Real.pi*η):ℝ):ℂ):=by
  unfold glidePaperSymbol actualLogWeight
  rw [Real.rpow_neg (actualLogLevel_pos 1 _).le,Real.rpow_neg (actualLogLevel_pos 2 _).le,
    Real.rpow_neg (actualLogLevel_pos 3 _).le,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  congr 1
  ring

theorem mainPaperWeight_fourier (s γ κ τ:ℝ)(g:GlideSchwartz)(η:ℝ):
    (𝓕 (mainPaperWeight s γ κ τ g)) η=glidePaperSymbol s γ κ τ η*(𝓕 g) η:=by
  unfold mainPaperWeight
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]

theorem mainPaperWeight_observe (α s γ κ τ t x:ℝ)(g:GlideSchwartz):
    glideObserve α t (mainPaperWeight (-s) (-γ) (-κ) (-τ) g) x=actualEndpointMultiplier α s γ κ τ t x g:=by
  let f:=mainPaperWeight (-s) (-γ) (-κ) (-τ) g
  let H:=fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier g ξ
  have hπ:0<2*Real.pi:=by positivity
  unfold glideObserve
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply]
  change (∫η:ℝ,Complex.exp ((2*Real.pi*(η*x):ℝ)*Complex.I) • glideWaveFourier α t f η)=_
  have HH:(∫η:ℝ,H (2*Real.pi*η))=(∫ξ:ℝ,H ξ)/(2*(Real.pi:ℂ)):=by
    rw [Measure.integral_comp_mul_left H (2*Real.pi),abs_of_pos (inv_pos.mpr hπ),Complex.real_smul,Complex.ofReal_inv]
    push_cast;ring
  change _=(∫ξ:ℝ,H ξ)/(2*(Real.pi:ℂ))
  rw [←HH]
  apply integral_congr_ae
  apply ae_of_all
  intro η
  unfold glideWaveFourier H actualFractionalPhysicalRayIntegrand actualEndpointFourier glidePhase actualPhaseExp
  simp only [one_mul,smul_eq_mul]
  rw [show (2*Real.pi*η)/(2*Real.pi)=η by field_simp]
  have HF: (𝓕 f) η=glidePaperSymbol (-s) (-γ) (-κ) (-τ) η*(𝓕 g) η:=mainPaperWeight_fourier _ _ _ _ g η
  rw [mainPaperInverse_symbol] at HF
  change _*(Complex.exp _*(𝓕 f) η)=_
  rw [HF,show ((x*(2*Real.pi*η)+t*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I=
     ((2*Real.pi*(η*x):ℝ):ℂ)*Complex.I+((t*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_add]
  ring

theorem mainPaperWeight_zeroTime (α s γ κ τ x:ℝ)(g:GlideSchwartz):
    mainPaperWeight (-s) (-γ) (-κ) (-τ) g x=actualEndpointMultiplier α s γ κ τ 0 x g:=by
  rw [←mainPaperWeight_observe,shortObserve_zero]

theorem mainPaperWeight_maximal_transport (α s γ κ τ d a b c x:ℝ)(g:GlideSchwartz):
    actualEndpointMaximal α s γ κ τ (mainPaperWeight (-d) (-a) (-b) (-c) g) x=
      actualEndpointMaximal α (s+d) (γ+a) (κ+b) (τ+c) g x:=by
  unfold actualEndpointMaximal
  congr 1
  funext t
  rw [←mainPaperWeight_observe,mainPaperWeight_add,←neg_add,←neg_add,←neg_add,←neg_add,mainPaperWeight_observe]

end
end R532
