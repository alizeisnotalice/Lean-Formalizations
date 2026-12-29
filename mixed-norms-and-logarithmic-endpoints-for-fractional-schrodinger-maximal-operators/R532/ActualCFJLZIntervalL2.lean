module
public import R532.ActualCFJLZDyadicIntegral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- True Cauchy--Schwarz for every physical frequency interval. -/
theorem frequencyIntegral_L2 {f:ℝ → ℂ}(hf:MemLp f 2 volume){B:ℝ}(hB:0 ≤ B)
    (hEnergy:(∫x,‖f x‖^2) ≤ B^2){a b:ℝ}(hab:a ≤ b):
    ‖∫x in Ico a b,f x‖ ≤ B*(b-a)^(1/2:ℝ) :=by
  let ν:Measure ℝ:=volume.restrict (Ico a b)
  haveI:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ico,ENNReal.ofReal_lt_top]⟩
  have hf':MemLp f 2 ν:=hf.restrict _
  have hfN:MemLp (fun x=>‖f x‖) (ENNReal.ofReal 2) ν:=by simpa using hf'.norm
  have h1:MemLp (fun _ :ℝ=>(1:ℝ)) (ENNReal.ofReal 2) ν:=memLp_const _
  have hconj:(2:ℝ).HolderConjugate 2:=by norm_num [Real.holderConjugate_iff]
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ (fun x=>norm_nonneg (f x))) (ae_of_all _ (fun _=>zero_le_one)) hfN h1
  simp only [mul_one,Real.rpow_two,one_pow] at H
  have hν: (∫_ :ℝ,(1:ℝ)∂ν)=b-a:=by
    simp [ν,hab]
  rw [hν] at H
  have hInt:Integrable (fun x=>‖f x‖^2) volume:=hf.integrable_norm_pow (by norm_num)
  have hE:(∫x,‖f x‖^2∂ν) ≤ B^2:=
    (setIntegral_le_integral hInt (ae_of_all _ (fun x=>sq_nonneg ‖f x‖))).trans hEnergy
  have hPow: (∫x,‖f x‖^2∂ν)^(1/2:ℝ) ≤ B:=by
    calc
      _ ≤ (B^2)^(1/2:ℝ):=Real.rpow_le_rpow (integral_nonneg (fun _=>sq_nonneg _)) hE (by norm_num)
      _=B:=by rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hB]
  calc
    _ ≤ ∫x,‖f x‖∂ν:=norm_integral_le_integral_norm _
    _ ≤ _:=H.trans (mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (sub_nonneg.mpr hab) _))

theorem measurable_frequencyIntegral {X:Type*}[MeasurableSpace X]
    (f:X×ℝ → ℂ)(hf:Measurable f)(s:Set ℝ):
    Measurable (fun z:X=>∫x in s,f (z,x)) :=by
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict s)).measurable

/-- The literal oscillatory Fourier integrand, with the 1/(2π)
normalization. Directional notation is identical to the source. -/
def physicalPhaseDensity (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)(ξ:ℝ):ℂ :=
  Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*h ξ/(2*(Real.pi:ℂ))

theorem physicalPhaseDensity_norm (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)(ξ:ℝ):
    ‖physicalPhaseDensity φ h z ξ‖=‖h ξ‖/(2*Real.pi) :=by
  unfold physicalPhaseDensity
  rw [norm_div,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.norm_real,abs_of_nonneg Real.pi_pos.le]

theorem physicalPhaseDensity_measurable (φ:ℝ → ℝ)(h:ℝ → ℂ)
    (hφ:Measurable φ)(hh:Measurable h):
    Measurable (fun p:Plane×ℝ=>physicalPhaseDensity φ h p.1 p.2):=by
  unfold physicalPhaseDensity
  have h1:Measurable (fun p:Plane×ℝ=>p.1.1*p.2+p.1.2*φ p.2):=
    ((measurable_fst.fst).mul measurable_snd).add
      ((measurable_fst.snd).mul (hφ.comp measurable_snd))
  exact (((Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))).mul (hh.comp measurable_snd)).div_const _)

end R532.CFJLZSelection
