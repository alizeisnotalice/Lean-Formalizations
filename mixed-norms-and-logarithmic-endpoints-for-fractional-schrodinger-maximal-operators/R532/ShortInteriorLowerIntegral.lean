module
public import R532.ShortInteriorPhaseLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorIntegrand (α s γ A:ℝ)(hA:0<A)(t x η:ℝ):ℂ:=
    Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      ((glidePhase α t η-1)*((shortInteriorWeight s γ (2*Real.pi*η):ℝ)*shortInteriorBump A hA η))

theorem shortInteriorIntegrand_integrable {α:ℝ}(hα:0<α)(s γ A:ℝ)(hA:0<A)(t x:ℝ):
    Integrable (shortInteriorIntegrand α s γ A hA t x):=by
  have H:Continuous (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(glidePhase α t η-1)):=by
    exact (by fun_prop:Continuous (fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I))).mul
      ((glidePhase_continuous hα t).sub continuous_const)
  have hB:∀η:ℝ,‖Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(glidePhase α t η-1)‖≤2:=by
    intro η
    rw [norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
    have H:=norm_sub_le (glidePhase α t η) (1:ℂ)
    rw [glidePhase_norm,norm_one] at H
    norm_num at H
    simpa using H
  have hI:Integrable (fun η:ℝ=>(𝓕 (shortInteriorTest s γ A hA)) η):=(𝓕 (shortInteriorTest s γ A hA)).integrable
  have hF:shortInteriorIntegrand α s γ A hA t x=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(glidePhase α t η-1)*(𝓕 (shortInteriorTest s γ A hA)) η:=by
    funext η;rw [shortInteriorIntegrand,shortInteriorTest_fourier];ring
  rw [hF]
  exact hI.bdd_mul H.aestronglyMeasurable (ae_of_all _ hB)

theorem shortInteriorTest_observe (α s γ A:ℝ)(hA:0<A)(t x:ℝ):
    shortDifferenceObserve α t (shortInteriorTest s γ A hA) x=∫η,shortInteriorIntegrand α s γ A hA t x η:=by
  rw [shortDifferenceObserve_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by dsimp only; rw [shortInteriorTest_fourier];rfl

theorem shortInteriorIntegrand_im {α A t x:ℝ}(hα:0<α)(hα1:α≤1)(hA:0<A)
    (ht:0≤t)(ht':t≤(1/4)*A^(-α))(hx:|x|≤1/(8*A))(s γ η:ℝ):
    (t*|2*Real.pi*η|^α/4)*shortInteriorWeight s γ (2*Real.pi*η)*(shortInteriorBump A hA η).re≤
      (shortInteriorIntegrand α s γ A hA t x η).im:=by
  by_cases h:shortInteriorBump A hA η=0
  · simp [shortInteriorIntegrand,h]
  · have hR:=shortInterior_phase_range hα hα1 hA ht ht' hx (shortInteriorBump_of_support hA h)
    have hB:=shortInterior_phase_im_lower hR.1 hR.2.1 hR.2.2
    have H:∀u:ℂ, (u*((shortInteriorWeight s γ (2*Real.pi*η):ℝ)*shortInteriorBump A hA η)).im=
        u.im*shortInteriorWeight s γ (2*Real.pi*η)*(shortInteriorBump A hA η).re:=by
      intro u
      have hIm:(shortInteriorBump A hA η).im=0:=by rw [shortInteriorBump_real];simp
      simp [Complex.mul_im,Complex.mul_re,hIm]
      ring
    unfold shortInteriorIntegrand glidePhase
    rw [←mul_assoc,H]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (shortInteriorWeight_pos _ _ _).le)
      (shortInteriorBump_nonneg hA η)

theorem shortInteriorIntegrand_nonneg {α A t x:ℝ}(hα:0<α)(hα1:α≤1)(hA:0<A)
    (ht:0≤t)(ht':t≤(1/4)*A^(-α))(hx:|x|≤1/(8*A))(s γ η:ℝ):
    0≤(shortInteriorIntegrand α s γ A hA t x η).im:=
  (by positivity [shortInteriorWeight_pos s γ (2*Real.pi*η),shortInteriorBump_nonneg hA η]:0≤
    (t*|2*Real.pi*η|^α/4)*shortInteriorWeight s γ (2*Real.pi*η)*(shortInteriorBump A hA η).re).trans
      (shortInteriorIntegrand_im hα hα1 hA ht ht' hx s γ η)

theorem shortInteriorTest_point_lower {α A t x:ℝ}(hα:0<α)(hα1:α≤1)(hA:1≤A)
    (ht:0≤t)(ht':t≤(1/4)*A^(-α))(hx:|x|≤1/(8*A))(s γ:ℝ):
    (4^(-|s|)*4^(-|γ|)*2^(-α)/(16*Real.pi))*t*A^α*A^(1-s)*(actualLogLevel 1 A)^(-γ)≤
      ‖shortDifferenceObserve α t (shortInteriorTest s γ A (by linarith)) x‖:=by
  have hA0:0<A:=by linarith
  let c:ℝ:=4^(-|s|)*4^(-|γ|)
  let d:=t*(A/2)^α/4*c*(A^(-s)*(actualLogLevel 1 A)^(-γ))
  let l:=A/(4*Real.pi)
  let r:=A/(2*Real.pi)
  have hπ:0<Real.pi:=Real.pi_pos
  have hI:Integrable (shortInteriorIntegrand α s γ A hA0 t x):=shortInteriorIntegrand_integrable hα _ _ _ _ _ _
  have hF:Integrable (fun η=> (shortInteriorIntegrand α s γ A hA0 t x η).im):=hI.im
  have hd:0≤d:=by unfold d c;positivity [actualLogLevel_pos 1 A]
  have hD:∀η∈Icc l r,d≤(shortInteriorIntegrand α s γ A hA0 t x η).im:=by
    intro η hη
    have hη0:0≤η:=(by unfold l;positivity:0≤l).trans hη.1
    have hηL:A/2≤|2*Real.pi*η|:=by
      rw [abs_of_nonneg (by positivity)]
      have H: A/(4*Real.pi)≤η:=hη.1
      have H':= (div_le_iff₀ (by positivity:0<4*Real.pi)).1 H
      nlinarith
    have hηU:|2*Real.pi*η|≤A:=by
      rw [abs_of_nonneg (by positivity)]
      have H:η≤A/(2*Real.pi):=hη.2
      have H':=(le_div_iff₀ (by positivity:0<2*Real.pi)).1 H
      linarith only [H',show η*(2*Real.pi)=2*Real.pi*η by ring]
    have hB:=shortInteriorBump_one hA0 ⟨hηL,hηU⟩
    have hW: c*(A^(-s)*(actualLogLevel 1 A)^(-γ))≤shortInteriorWeight s γ (2*Real.pi*η):=
      (shortInteriorWeight_compare hA ⟨by linarith,by linarith⟩ s γ).1
    have H:=shortInteriorIntegrand_im hα hα1 hA0 ht ht' hx s γ η
    rw [hB,Complex.one_re,mul_one] at H
    refine le_trans ?_ H
    unfold d
    rw [mul_assoc (t*(A/2)^α/4) c]
    apply mul_le_mul _ hW (by positivity [actualLogLevel_pos 1 A]) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hηL hα.le) ht) (by norm_num)
  have hE: (r-l)*d≤∫η,(shortInteriorIntegrand α s γ A hA0 t x η).im:=by
    have hConst:IntegrableOn (fun _:ℝ=>d) (Icc l r):=
      integrableOn_const (by finiteness)
    calc
      _=(∫η in Icc l r,d):=by
        have H:l≤r:=by
          unfold l r
          apply div_le_div_of_nonneg_left hA0.le (by positivity)
          linarith
        rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr H),smul_eq_mul]
      _≤∫η in Icc l r,(shortInteriorIntegrand α s γ A hA0 t x η).im:=by
        apply integral_mono_ae hConst hF.integrableOn
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with η hη
        exact hD η hη
      _≤_:=setIntegral_le_integral hF (ae_of_all _ (shortInteriorIntegrand_nonneg hα hα1 hA0 ht ht' hx s γ)) 
  have hObs:=shortInteriorTest_observe α s γ A hA0 t x
  rw [hObs]
  have hN: (∫η,(shortInteriorIntegrand α s γ A hA0 t x η).im)≤‖∫η,shortInteriorIntegrand α s γ A hA0 t x η‖:=by
    change (∫η,RCLike.im (shortInteriorIntegrand α s γ A hA0 t x η))≤_
    rw [integral_im hI]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  refine le_trans ?_ (hE.trans hN)
  unfold r l d c
  rw [Real.div_rpow hA0.le (by norm_num),Real.rpow_neg (by norm_num:0≤(2:ℝ)),show (1-s)=1+(-s) by ring,
    Real.rpow_add hA0,Real.rpow_one]
  field_simp
  <;> ring_nf <;> linarith

end
end R532
