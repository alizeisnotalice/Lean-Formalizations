module
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal FourierTransform
noncomputable section

def poissonSymbol (a:ℝ) (ξ:ℝ) : ℂ :=
  (Real.exp (-2*Real.pi*a*|ξ|):ℂ)

def hilbertSymbol (ξ:ℝ):ℂ:=if ξ≤0 then Complex.I else -Complex.I

def conjugateSymbol (a:ℝ) (ξ:ℝ):ℂ:=poissonSymbol a ξ*hilbertSymbol ξ

def poissonKernel (a x:ℝ):ℂ:=(a/(Real.pi*(a^2+x^2)):ℝ)

def conjugateKernel (a x:ℝ):ℂ:=(x/(Real.pi*(a^2+x^2)):ℝ)

theorem hilbertSymbol_measurable : Measurable hilbertSymbol :=
  measurable_const.ite measurableSet_Iic measurable_const

theorem hilbertSymbol_norm (ξ:ℝ):‖hilbertSymbol ξ‖=1:=by
  unfold hilbertSymbol
  split <;> simp

theorem poissonSymbol_measurable (a:ℝ):Measurable (poissonSymbol a):=by
  unfold poissonSymbol
  fun_prop

theorem conjugateSymbol_measurable (a:ℝ):Measurable (conjugateSymbol a):=
  (poissonSymbol_measurable a).mul hilbertSymbol_measurable

theorem poissonSymbol_norm {a:ℝ} (ha:0<a) (ξ:ℝ):‖poissonSymbol a ξ‖≤1:=by
  unfold poissonSymbol
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos,abs_nonneg ξ,mul_nonneg (mul_nonneg Real.pi_pos.le ha.le) (abs_nonneg ξ)])

theorem poissonSymbol_integrable {a:ℝ} (ha:0<a):Integrable (poissonSymbol a) := by
  apply (integrableOn_univ.mp ?_)
  rw [←Iic_union_Ioi (a:= (0:ℝ))]
  apply IntegrableOn.union
  · have h:IntegrableOn (fun ξ:ℝ=>Complex.exp ((2*Real.pi*a:ℝ)*ξ)) (Iic 0):=by
      apply integrableOn_exp_mul_complex_Iic
      simp
      positivity
    refine h.congr_fun (fun ξ hξ=>?_) measurableSet_Iic
    have hξ':ξ≤0:=hξ
    simp [poissonSymbol,abs_of_nonpos hξ',←Complex.ofReal_exp,←Complex.ofReal_mul]
  · have h:IntegrableOn (fun ξ:ℝ=>Complex.exp ((-2*Real.pi*a:ℝ)*ξ)) (Ioi 0):=by
      apply integrableOn_exp_mul_complex_Ioi
      simp
      nlinarith [mul_pos Real.pi_pos ha]
    refine h.congr_fun (fun ξ hξ=>?_) measurableSet_Ioi
    have hξ':0<ξ:=hξ
    simp [poissonSymbol,abs_of_pos hξ',←Complex.ofReal_mul,←Complex.ofReal_neg,←Complex.ofReal_exp]

theorem conjugateSymbol_integrable {a:ℝ} (ha:0<a):Integrable (conjugateSymbol a):=by
  apply (poissonSymbol_integrable ha).mono (conjugateSymbol_measurable a).aestronglyMeasurable
  filter_upwards [] with ξ
  rw [conjugateSymbol,norm_mul,hilbertSymbol_norm,mul_one]

def laplaceCoeff (a x:ℝ) : ℂ := 2*Real.pi*((a:ℂ)+x*Complex.I)

theorem laplaceCoeff_re (a x:ℝ):(laplaceCoeff a x).re=2*Real.pi*a:=by
  simp [laplaceCoeff,Complex.mul_re]

theorem poissonFourier_split {a:ℝ} (ha:0<a) (x:ℝ) :
    (𝓕⁻ (poissonSymbol a)) x=
      1/(laplaceCoeff a x) + 1/(laplaceCoeff a (-x)) := by
  let f:ℝ→ℂ:=fun ξ=>Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*poissonSymbol a ξ
  have hEq:(𝓕⁻ (poissonSymbol a)) x=∫ξ,f ξ:=by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [f,smul_eq_mul,Complex.ofReal_neg]
    congr 2
    push_cast
    ring
  have hP:∀ξ∈Ioi (0:ℝ),f ξ=Complex.exp (-laplaceCoeff a (-x)*ξ):=by
    intro ξ hξ
    have hξ':0<ξ:=hξ
    unfold f poissonSymbol laplaceCoeff
    rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_pos hξ']
    congr 1
    simp
    ring
  have hN:∀ξ∈Iic (0:ℝ),f ξ=Complex.exp (laplaceCoeff a x*ξ):=by
    intro ξ hξ
    have hξ':ξ≤0:=hξ
    unfold f poissonSymbol laplaceCoeff
    rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_nonpos hξ']
    congr 1
    simp
    ring
  have hR:0<(laplaceCoeff a x).re:=by rw [laplaceCoeff_re];positivity
  have hL:(-laplaceCoeff a (-x)).re<0:=by rw [Complex.neg_re,laplaceCoeff_re];nlinarith [mul_pos Real.pi_pos ha]
  have hiN:IntegrableOn f (Iic 0):=(integrableOn_exp_mul_complex_Iic hR 0).congr_fun (fun ξ hξ=>(hN ξ hξ).symm) measurableSet_Iic
  have hiP:IntegrableOn f (Ioi 0):=(integrableOn_exp_mul_complex_Ioi hL 0).congr_fun (fun ξ hξ=>(hP ξ hξ).symm) measurableSet_Ioi
  rw [hEq,←intervalIntegral.integral_Iic_add_Ioi hiN hiP,
    setIntegral_congr_fun measurableSet_Iic hN,setIntegral_congr_fun measurableSet_Ioi hP,
    integral_exp_mul_complex_Iic hR,integral_exp_mul_complex_Ioi hL]
  simp

end
end R604
