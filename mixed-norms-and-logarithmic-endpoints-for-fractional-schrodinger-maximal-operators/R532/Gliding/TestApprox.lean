module
public import R532.Gliding.PeriodicFourier
public import R532.Gliding.TimeScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideTestComplex (x:ℝ):ℂ:=(glideRecurrenceTest x:ℂ)

theorem glideTestComplex_smooth:ContDiff ℝ 3 glideTestComplex:=
  Complex.ofRealCLM.contDiff.comp (glideRecurrenceTest_smooth.of_le (by norm_num))

theorem glideTestComplex_periodic:Function.Periodic glideTestComplex (2*Real.pi):=
  fun x=>congrArg Complex.ofReal (glideRecurrenceTest_periodic x)

def glideTestCoeff (k:ℤ):ℂ:=glidePeriodicCoeff glideTestComplex k

def glideTestCoeffTotal:ℝ:=∑' k:ℤ,(1+|(k:ℝ)|)*‖glideTestCoeff k‖

theorem glideTestCoeffTotal_nonneg:0≤glideTestCoeffTotal:=tsum_nonneg (fun _=>by positivity)

theorem glideTestCoeff_summable:Summable (fun k=>‖glideTestCoeff k‖):=
  glidePeriodicCoeff_summable glideTestComplex_smooth glideTestComplex_periodic

theorem glideTestCoeff_weightedSummable:Summable (fun k:ℤ=>(1+|(k:ℝ)|)*‖glideTestCoeff k‖):=
  glidePeriodicCoeff_normsummable glideTestComplex_smooth glideTestComplex_periodic

theorem glideTestCoeff_zero:glideTestCoeff 0=(glideRecurrenceMean:ℂ):=by
  unfold glideTestCoeff glidePeriodicCoeff glideRecurrenceMean
  simp only [Int.cast_zero,neg_zero,zero_mul,actualPhaseExp,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  unfold glideTestComplex
  rw [show (∫ (x:ℝ) in Set.Ioc 0 (2*Real.pi),(glideRecurrenceTest x:ℂ))=(↑(∫ (x:ℝ) in Set.Ioc 0 (2*Real.pi),glideRecurrenceTest x):ℂ) from (integral_complex_ofReal (f:=glideRecurrenceTest))]
  rw [Complex.real_smul,Complex.ofReal_mul]

def glideTestPoly (m:ℕ)(x:ℝ):ℂ:=
  ∑k∈glideTimeFreqs m,glideTestCoeff k*actualPhaseExp (fun t=>(k:ℝ)*t) x

theorem glideTestPoly_bound (m:ℕ)(x:ℝ):‖glideTestPoly m x‖≤glideTestCoeffTotal:=by
  unfold glideTestPoly
  calc
    _ ≤ ∑ k∈glideTimeFreqs m,‖glideTestCoeff k*actualPhaseExp (fun t=>(k:ℝ)*t) x‖:=norm_sum_le _ _
    _ = ∑ k∈glideTimeFreqs m,‖glideTestCoeff k‖:=by simp only [norm_mul,actualPhaseExp_norm,mul_one]
    _ ≤ ∑'k:ℤ,‖glideTestCoeff k‖:=glideTestCoeff_summable.sum_le_tsum _ (fun _ _=>norm_nonneg _)
    _ ≤ _:=glideTestCoeff_summable.tsum_le_tsum (fun k=>le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (k:ℝ)])) glideTestCoeff_weightedSummable

theorem glideTestPoly_error {m:ℕ}(hm:0<m)(x:ℝ):
    ‖glideTestComplex x-glideTestPoly m x‖≤glideTestCoeffTotal/(m:ℝ)^4:=by
  let I:=glideTimeFreqs m
  let a:ℤ→ℂ:=fun k=>glideTestCoeff k*actualPhaseExp (fun t=>(k:ℝ)*t) x
  let w:ℤ→ℝ:=fun k=>(1+|(k:ℝ)|)*‖glideTestCoeff k‖
  have hA:Summable (fun k=>‖a k‖):=by simpa only [a,norm_mul,actualPhaseExp_norm,mul_one] using glideTestCoeff_summable
  have h:=hA.of_norm.sum_add_tsum_compl (s:=I)
  have hS:HasSum a (glideTestComplex x):=glidePeriodicCoeff_expansion glideTestComplex_smooth glideTestComplex_periodic x
  rw [hS.tsum_eq] at h
  have hEq:glideTestComplex x-glideTestPoly m x=∑'k:{i:ℤ // i∉I},a k:=by
    change glideTestComplex x-(∑k∈I,a k)=_
    linear_combination -h
  rw [hEq]
  calc
    _ ≤ ∑'k:{i:ℤ // i∉I},‖a k‖:=norm_tsum_le_tsum_norm (hA.subtype _)
    _ ≤ ∑'k:{i:ℤ // i∉I},w k/(m:ℝ)^4:=by
      apply (hA.subtype _).tsum_le_tsum _ ((glideTestCoeff_weightedSummable.subtype _).div_const _)
      intro k
      have hk: ¬ (-(m:ℤ)^4≤(k:ℤ) ∧ (k:ℤ)≤(m:ℤ)^4):=by simpa only [I,glideTimeFreqs,Finset.mem_Icc] using k.2
      have hk':(m:ℝ)^4 ≤ |(k.val:ℝ)|:=by
        have hh:(m:ℤ)^4≤|k.val|:=by rw [le_abs];omega
        exact_mod_cast hh
      have hMp:0<(m:ℝ)^4:=by positivity
      apply (le_div_iff₀ hMp).mpr
      change ‖a k‖*(m:ℝ)^4 ≤ w k
      simp only [a,w,norm_mul,actualPhaseExp_norm,mul_one]
      calc
        _ ≤ ‖glideTestCoeff k‖*(1+|(k.val:ℝ)|):=by gcongr;linarith
        _ = _:=mul_comm _ _
    _ = (∑'k:{i:ℤ // i∉I},w k)/(m:ℝ)^4:=tsum_div_const
    _ ≤ _:=div_le_div_of_nonneg_right (glideTestCoeff_weightedSummable.tsum_subtype_le w {i:ℤ | i∉I} (fun _=>by positivity)) (by positivity)

end
end R532
