module
public import R532.CubicStoppingLogSeries
public import R532.CubicStoppingTerminalSpectrum
public import R532.Gliding.PaperWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped SchwartzMap FourierTransform Topology ENNReal Classical
noncomputable section
set_option maxHeartbeats 6000000

def cubicPhysicalWeight (α γ κ:ℝ):CubicWeight:=
  (SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)).toLinearMap

theorem cubicPhysicalWeight_fourier (α γ κ:ℝ)(f:CubicSchwartz)(ξ:ℝ):
    (𝓕 (cubicPhysicalWeight α γ κ f)) ξ=glidePaperSymbol (α/6) 0 γ κ ξ*(𝓕 f) ξ:=by
  unfold cubicPhysicalWeight
  change (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ) f)) ξ=_
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _)]
  rfl

theorem cubicPhysicalWeight_symbol_pos (α γ κ ξ:ℝ):
    0<(actualJapanese (2*Real.pi*ξ)^(α/6)*actualLogWeight 0 γ κ (2*Real.pi*ξ)):=by
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) _) (actualLogWeight_pos _ _ _ _)

theorem cubicPhysicalWeight_symbol_ne (α γ κ ξ:ℝ):
    glidePaperSymbol (α/6) 0 γ κ ξ≠0:=by
  unfold glidePaperSymbol
  exact_mod_cast (cubicPhysicalWeight_symbol_pos α γ κ ξ).ne'

theorem cubicPhysicalWeight_support (α γ κ:ℝ)(f:CubicSchwartz)(ξ:ℝ)
    (h:(𝓕 (cubicPhysicalWeight α γ κ f)) ξ=0):(𝓕 f) ξ=0:=by
  rw [cubicPhysicalWeight_fourier] at h
  exact (mul_eq_zero.mp h).resolve_left (cubicPhysicalWeight_symbol_ne α γ κ ξ)

theorem cubicLogWeight_global_lower (γ κ:ℝ)(hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃m:ℝ,0<m ∧ ∀x,m≤actualLogWeight 0 γ κ x:=by
  obtain ⟨R,hR⟩:=eventually_atTop.mp (hW.and (eventually_ge_atTop (1:ℝ)))
  have hR1:1≤R:=(hR R le_rfl).2
  have hC:IsCompact (Icc (-R) R):=isCompact_Icc
  have hNe:(Icc (-R) R).Nonempty:=⟨0,by constructor <;> linarith⟩
  obtain ⟨x,hx,hMin⟩:=hC.exists_isMinOn hNe (actualLogWeight_smooth 0 γ κ).continuous.continuousOn
  let m:=min 1 (actualLogWeight 0 γ κ x)
  refine ⟨m,lt_min (by norm_num) (actualLogWeight_pos _ _ _ _),?_⟩
  intro y
  by_cases h:|y|≤R
  · exact (min_le_right _ _).trans (hMin (abs_le.mp h))
  · have hY:R≤|y|:=(lt_of_not_ge h).le
    have hy:actualLogWeight 0 γ κ y=actualLogWeight 0 γ κ |y|:=by
      by_cases hh:0≤y
      · rw [abs_of_nonneg hh]
      · rw [abs_of_nonpos (le_of_not_ge hh),cubicLogWeight_even]
    rw [hy]
    exact (min_le_left _ _).trans (hR _ hY).1

theorem cubicPhysicalWeight_raw_L2 {α:ℝ}(hα:0<α)(γ κ:ℝ)
    (hW:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x):
    ∃m>0,∀f:CubicSchwartz, m*‖f.toLp 2‖≤‖(cubicPhysicalWeight α γ κ f).toLp 2‖:=by
  obtain ⟨m,hm,hLower⟩:=cubicLogWeight_global_lower γ κ hW
  refine ⟨m,hm,?_⟩
  intro f
  have hPoint:∀ξ:ℝ,m*‖(𝓕 f) ξ‖≤‖(𝓕 (cubicPhysicalWeight α γ κ f)) ξ‖:=by
    intro ξ
    rw [cubicPhysicalWeight_fourier,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold glidePaperSymbol
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cubicPhysicalWeight_symbol_pos _ _ _ _)]
    exact (hLower _).trans (le_mul_of_one_le_left (actualLogWeight_pos _ _ _ _).le (Real.one_le_rpow (actualJapanese_ge_one _) (by positivity)))
  have hSq:∀ξ:ℝ,m^2*‖(𝓕 f) ξ‖^2≤‖(𝓕 (cubicPhysicalWeight α γ κ f)) ξ‖^2:=by
    intro ξ;rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) (hPoint ξ) 2
  have H:=integral_mono ((cubic_schwartz_square_integrable (𝓕 f)).const_mul (m^2))
    (cubic_schwartz_square_integrable (𝓕 (cubicPhysicalWeight α γ κ f))) hSq
  rw [integral_const_mul,SchwartzMap.integral_norm_sq_fourier,SchwartzMap.integral_norm_sq_fourier,
    ←cubic_schwartz_L2_sq,←cubic_schwartz_L2_sq,←mul_pow] at H
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp H

end
end R532
