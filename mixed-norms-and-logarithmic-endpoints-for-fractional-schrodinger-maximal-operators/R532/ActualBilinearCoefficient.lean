module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def interpExponent (p:ℝ)(z:ℂ):ℂ:=(p:ℂ)*((1-z)/2+z/3)

def interpCoeff (p:ℝ)(c z:ℂ):ℂ:=
  if c=0 then 0 else c/(‖c‖:ℂ)*Complex.exp (interpExponent p z*(Real.log ‖c‖:ℝ))

theorem interpExponent_re (p:ℝ)(z:ℂ):
    (interpExponent p z).re=p*((1-z.re)/2+z.re/3):=by
  unfold interpExponent
  norm_num [Complex.mul_re,Complex.div_re,Complex.normSq_ofNat]

theorem interpCoeff_differentiable (p:ℝ)(c:ℂ):Differentiable ℂ (interpCoeff p c):=by
  unfold interpCoeff
  split
  · exact differentiable_const _
  · unfold interpExponent
    fun_prop

theorem interpCoeff_zero (p:ℝ)(z:ℂ):interpCoeff p 0 z=0:=by simp [interpCoeff]

theorem interpCoeff_norm {p:ℝ}(hp:0<p)(c z:ℂ)(hz:0≤z.re ∧ z.re≤1):
    ‖interpCoeff p c z‖=‖c‖^(p*((1-z.re)/2+z.re/3)):=by
  have hExp:0<p*((1-z.re)/2+z.re/3):=by
    apply mul_pos hp
    linarith [hz.2]
  by_cases h:c=0
  · simp [h,interpCoeff,Real.zero_rpow hExp.ne']
  have hc:0<‖c‖:=norm_pos_iff.mpr h
  simp only [interpCoeff,if_neg h,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le,div_self hc.ne',one_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,interpExponent_re]
  rw [Real.rpow_def_of_pos hc]
  congr 1
  ring

theorem interpCoeff_at_real {p θ:ℝ}(hp:0<p)(hθ:0≤θ ∧ θ≤1)
    (hP:p*((1-θ)/2+θ/3)=1)(c:ℂ):
    interpCoeff p c θ=c:=by
  by_cases h:c=0
  · simp [h,interpCoeff]
  have hc:0<‖c‖:=norm_pos_iff.mpr h
  have hE:interpExponent p θ=1:=by
    unfold interpExponent
    exact_mod_cast hP
  rw [interpCoeff,if_neg h,hE,one_mul,←Complex.ofReal_exp,Real.exp_log hc]
  exact div_mul_cancel₀ _ (by exact_mod_cast hc.ne')

theorem interpCoeff_strip_bound {p:ℝ}(hp:0<p)(c z:ℂ)(hz:0≤z.re ∧ z.re≤1):
    ‖interpCoeff p c z‖≤max 1 (‖c‖^p):=by
  rw [interpCoeff_norm hp c z hz]
  by_cases h:‖c‖≤1
  · exact (Real.rpow_le_one (norm_nonneg _) h (by positivity [hz.1,sub_nonneg.mpr hz.2])).trans (le_max_left _ _)
  · refine (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) ?_).trans (le_max_right _ _)
    apply mul_le_of_le_one_right hp.le
    linarith [hz.1,hz.2]

end
end R532.Bilinear
