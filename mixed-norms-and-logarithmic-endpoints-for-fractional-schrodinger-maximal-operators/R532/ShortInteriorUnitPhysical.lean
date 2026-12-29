module
public import R532.ShortInteriorOperatorNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- Unnormalized physical frequency convention; this is the original
endpoint multiplier at the single logarithmic weight. -/
def shortInteriorPhysicalObserve (α s γ t x:ℝ)(g:GlideSchwartz):ℂ:=
  (∫ξ:ℝ,(((actualJapanese ξ)^(-s)/actualLogWeight γ 0 0 ξ:ℝ):ℂ)*
    actualPhaseExp (fun y=>1*x*y+t*|y|^α) ξ*(𝓕 g) (ξ/(2*Real.pi)))/(2*(Real.pi:ℂ))

theorem shortInterior_weighted_fourier (s γ:ℝ)(f:GlideSchwartz)(η:ℝ):
    (𝓕 (shortWeightedInput s γ f)) η=glidePaperSymbol s γ 0 0 η*(𝓕 f) η:=by
  unfold shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]

theorem shortInterior_physical_inverse_symbol (s γ η:ℝ):
    (((actualJapanese (2*Real.pi*η))^(-s)/actualLogWeight γ 0 0 (2*Real.pi*η):ℝ):ℂ)*glidePaperSymbol s γ 0 0 η=1:=by
  unfold glidePaperSymbol
  rw [←Complex.ofReal_mul,←Complex.ofReal_one]
  congr 1
  have hJ:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hW:=actualLogWeight_pos γ 0 0 (2*Real.pi*η)
  rw [Real.rpow_neg hJ.le]
  field_simp [hW.ne', (Real.rpow_pos_of_pos hJ s).ne']

theorem shortInteriorPhysicalObserve_eq (α s γ t x:ℝ)(f:GlideSchwartz):
    shortInteriorPhysicalObserve α s γ t x (shortWeightedInput s γ f)=glideObserve α t f x:=by
  let g:=shortWeightedInput s γ f
  let F:=fun ξ:ℝ=>(((actualJapanese ξ)^(-s)/actualLogWeight γ 0 0 ξ:ℝ):ℂ)*
    actualPhaseExp (fun y=>1*x*y+t*|y|^α) ξ*(𝓕 g) (ξ/(2*Real.pi))
  have hπ:0<2*Real.pi:=by positivity
  change (∫ξ,F ξ)/(2*(Real.pi:ℂ))=_
  calc
    _=∫η,F ((2*Real.pi)*η):=by
      rw [Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr hπ),Complex.real_smul]
      push_cast
      ring
    _=glideObserve α t f x:=by
      unfold glideObserve glideWaveFourier
      rw [Real.fourierInv_eq']
      simp only [Real.inner_apply,smul_eq_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        unfold F g actualPhaseExp
        dsimp only
        rw [show (2*Real.pi*η)/(2*Real.pi)=η by field_simp,
          shortInterior_weighted_fourier]
        have HP:Complex.exp ((↑(1*x*(2*Real.pi*η)+t*|2*Real.pi*η|^α):ℂ)*Complex.I)
            =Complex.exp ((↑(2*Real.pi*(η*x)):ℂ)*Complex.I)*glidePhase α t η:=by
          unfold glidePhase
          rw [←Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [HP]
        calc
          _=((((actualJapanese (2*Real.pi*η))^(-s)/actualLogWeight γ 0 0 (2*Real.pi*η):ℝ):ℂ)*glidePaperSymbol s γ 0 0 η)*
              (Complex.exp ((↑(2*Real.pi*(η*x)):ℂ)*Complex.I)*(glidePhase α t η*(𝓕 f) η)):=by ring
          _=_:=by rw [shortInterior_physical_inverse_symbol,one_mul])

theorem shortInterior_glideObserve_zero (α:ℝ)(f:GlideSchwartz)(x:ℝ):
    glideObserve α 0 f x=f x:=by
  have hF:glideWaveFourier α 0 f=(𝓕 f:GlideSchwartz):=by
    funext η
    unfold glideWaveFourier glidePhase
    simp
  unfold glideObserve
  rw [hF,SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]

end
end R532
