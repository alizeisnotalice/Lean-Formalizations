module
public import R532.ActualFocusingGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Passage from actual Lebesgue powers to the literal maximal norms. -/
theorem actualMaximal_strong_of_power {α s p q:ℝ}(hα:0<α)(hs:0<s)(hp:0<p)(hq:0<q)
    (H:∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (∫⁻x,(actualEndpointMaximal α s 0 0 0 g x)^q)≤K*(∫⁻x,‖g x‖ₑ^p)^(q/p)):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α s 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨K,hK,hPower⟩:=H
  let L:ℝ≥0∞:=K^(1/q)
  have hL:L≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  refine ⟨1+L.toReal,by have H:=ENNReal.toReal_nonneg (a:=L);linarith,?_⟩
  intro g
  let M:=actualEndpointMaximal α s 0 0 0 g
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hs 0 0 0 g
  have hN:=ENNReal.rpow_le_rpow (hPower g) (by positivity:0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/q),←ENNReal.rpow_mul,
    show q/p*(1/q)=1/p by field_simp [hp.ne',hq.ne']] at hN
  change eLpNorm M (ENNReal.ofReal q) volume≤_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le,ENNReal.toReal_ofReal hp.le]
  change (∫⁻x,(M x)^q)^(1/q)≤_
  refine hN.trans ?_
  apply mul_le_mul_left
  change L≤ENNReal.ofReal (1+L.toReal)
  exact (le_of_eq (ENNReal.ofReal_toReal hL).symm).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem actualFocusing_full_strong_of_mass {α p q q₁:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)
    (hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q)(hMass:ActualFocusingMass α p q₁):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=
  actualMaximal_strong_of_power hα (actualFocusingOrder_pos hα hα1 hp hpq)
    (by linarith) (by linarith) (actualFocusing_full_power_of_mass hα hα1 hp hpq hq₁ hqq hMass)

theorem actualFocusing_full_strong_small {α p q:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3)
    (hpq:p≤q)(hq:2*p/(p-1)<q):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualFocusingOrder α p q) 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=
  actualMaximal_strong_of_power hα (actualFocusingOrder_pos hα hα1 hp hpq)
    (by linarith) (by linarith) (actualFocusing_full_power_small hα hα1 hp hp3 hpq hq)

theorem actualFocusing_full_strong_cubic {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:3<q):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualFocusingOrder α 3 q) 0 0 0 g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal 3) volume:=
  actualMaximal_strong_of_power hα (actualFocusingOrder_pos hα hα1 (by norm_num) hq.le)
    (by norm_num) (by linarith) (actualFocusing_full_power_cubic hα hα1 hq)
end
end R532
