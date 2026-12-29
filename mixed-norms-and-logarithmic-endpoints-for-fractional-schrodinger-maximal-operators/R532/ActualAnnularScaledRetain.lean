module
public import R532.ActualAnnularCubicWidth

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

theorem scaled_window_eq {S:ℝ}(hS:0<S)(X R y:ℝ):
    y∈actualSpatialWindow (X/S) (R/S)↔S*y∈actualSpatialWindow X R:=by
  unfold actualSpatialWindow
  constructor <;> intro h <;> constructor
  · apply (div_le_iff₀ Real.two_pi_pos).mpr
    have H: X/S-R/S≤y*(2*Real.pi):=(div_le_iff₀ Real.two_pi_pos).mp h.1
    have H':(X-R)/S≤y*(2*Real.pi):=by convert H using 1;ring
    have H'' := (div_le_iff₀ hS).mp H'
    convert H'' using 1;ring
  · apply (le_div_iff₀ Real.two_pi_pos).mpr
    have H:y*(2*Real.pi)≤X/S+R/S:=(le_div_iff₀ Real.two_pi_pos).mp h.2
    have H':y*(2*Real.pi)≤(X+R)/S:=by convert H using 1;ring
    have H'' := (le_div_iff₀ hS).mp H'
    convert H'' using 1;ring
  · apply (div_le_iff₀ Real.two_pi_pos).mpr
    have H:X-R≤(S*y)*(2*Real.pi):=(div_le_iff₀ Real.two_pi_pos).mp h.1
    rw[←sub_div]
    exact (div_le_iff₀ hS).mpr (by convert H using 1;ring)
  · apply (le_div_iff₀ Real.two_pi_pos).mpr
    have H:(S*y)*(2*Real.pi)≤X+R:=(le_div_iff₀ Real.two_pi_pos).mp h.2
    rw[←add_div]
    exact (le_div_iff₀ hS).mpr (by convert H using 1;ring)

/-- Literal truncated physical L^p amplitude after rescaling. -/
theorem scaled_retain_power (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S)
    (hν:ν=(a+b)/2)(hWidth:S*(b-a)≤1)(X R p:ℝ)(hp:0<p):
    (∫y,‖actualSpatialRetain (scaledFreqVector h hh hLp a b ν S hS) (X/S) (R/S) y‖^p)=
      S⁻¹*(∫y in actualSpatialWindow X R,‖𝓕⁻ ((Ico a b).indicator h) y‖^p):=by
  let F:=fun y=>‖𝓕⁻ ((Ico a b).indicator h) y‖^p
  have he:(fun y=>‖actualSpatialRetain (scaledFreqVector h hh hLp a b ν S hS) (X/S) (R/S) y‖^p)=ᵐ[volume]
      fun y=>(actualSpatialWindow X R).indicator F (S*y):=by
    filter_upwards[actualSpatialRetain_ae (scaledFreqVector h hh hLp a b ν S hS) (X/S) (R/S),
      scaledFreqVector_inverse_ae h hh hLp a b ν S hS hν hWidth] with y hy hInv
    rw[hy]
    by_cases H:y∈actualSpatialWindow (X/S) (R/S)
    · rw[indicator_of_mem H,indicator_of_mem ((scaled_window_eq hS X R y).mp H),hInv,norm_mul,linePhase_norm,one_mul]
    · have H':S*y∉actualSpatialWindow X R:=fun h=>H ((scaled_window_eq hS X R y).mpr h)
      rw[indicator_of_notMem H,indicator_of_notMem H',norm_zero,Real.zero_rpow hp.ne']
  rw[integral_congr_ae he,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hS),smul_eq_mul,integral_indicator (actualSpatialWindow_measurable _ _)]

theorem retain_support_ae (h:LineL2)(X R:ℝ):
    ∀ᵐ y∂volume,y∈actualSpatialWindow X R∨actualSpatialRetain h X R y=0:=by
  filter_upwards[actualSpatialRetain_ae h X R] with y hy
  by_cases H:y∈actualSpatialWindow X R
  · exact Or.inl H
  · right;rw[hy,indicator_of_notMem H]

end
end R532.CFJLZSelection
