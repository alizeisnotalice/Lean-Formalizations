module
public import R532.ShortInteriorLowPhaseProduct

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowGeneratorSymbol (α s γ A t u:ℝ):ℂ:=
    (shortInteriorLowAmplitude α s γ u:ℂ)*shortInteriorLowPhaseCut α A t u

theorem shortInteriorLowGeneratorSymbol_smooth (α s γ A t:ℝ):ContDiffOn ℝ ∞ (shortInteriorLowGeneratorSymbol α s γ A t) (Ioi 0):=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (shortInteriorLowAmplitude_smooth α s γ)).mul (shortInteriorLowPhaseCut_smooth α A t)

theorem shortInteriorLowGeneratorSymbol_zero {A u:ℝ}(hA:0<A)(hu:2*A≤u)(α s γ t:ℝ):shortInteriorLowGeneratorSymbol α s γ A t u=0:=by
  unfold shortInteriorLowGeneratorSymbol;rw [shortInteriorLowPhaseCut_zero hA hu,mul_zero]

theorem shortInteriorLowGeneratorSymbol_deriv_bound {α s γ A t u K L:ℝ}(hu:0<u)(hA:0<A)
    (hK:0≤K)(hL:0≤L)
    (hF:u* |deriv (shortInteriorLowAmplitude α s γ) u|≤K*shortInteriorLowAmplitude α s γ u)
    (hG:‖shortInteriorLowPhaseCut α A t u‖≤1 ∧ u*‖deriv (shortInteriorLowPhaseCut α A t) u‖≤L*(u/A)^α ∧
      u^2*‖deriv (deriv (shortInteriorLowPhaseCut α A t)) u‖≤L*(u/A)^α):
    u*‖deriv (deriv (shortInteriorLowGeneratorSymbol α s γ A t)) u‖≤
      u* |deriv (deriv (shortInteriorLowAmplitude α s γ)) u|+(2*K+1)*L*shortInteriorLowAmplitude α s γ u*(u^ (α-1)/A^α):=by
  let f:=shortInteriorLowAmplitude α s γ
  let g:=shortInteriorLowPhaseCut α A t
  let m:=shortInteriorLowGeneratorSymbol α s γ A t
  have hf:=shortInteriorLowAmplitude_smooth α s γ
  have hg:=shortInteriorLowPhaseCut_smooth α A t
  have hfC:ContDiffOn ℝ ∞ (fun u=>(f u:ℂ)) (Ioi 0):=Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have h2:deriv (deriv m) u=((deriv (deriv f) u:ℝ):ℂ)*g u+2*((deriv f u:ℝ):ℂ)*deriv g u+(f u:ℂ)*deriv (deriv g) u:=by
    change deriv (deriv (fun u=>(f u:ℂ)*g u)) u=_
    rw [shortInterior_complex_product_deriv2 hfC hg hu,shortInterior_ofReal_deriv hf hu,shortInterior_ofReal_deriv2 hf hu]
  have hf0:0<f u:=shortInteriorLowAmplitude_pos hu _ _ _
  change u*‖deriv (deriv m) u‖≤u* |deriv (deriv f) u|+(2*K+1)*L*f u*(u^(α-1)/A^α)
  rw [h2]
  apply le_of_mul_le_mul_left _ hu
  have hJ:u*(u^(α-1)/A^α)=(u/A)^α:=by rw [Real.rpow_sub hu,Real.rpow_one,Real.div_rpow hu.le hA.le];field_simp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hu.le) hu.le).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hf0,Complex.norm_ofNat]
  calc
    _=(u^2* |deriv (deriv f) u|)*‖g u‖+2*(u* |deriv f u|)*(u*‖deriv g u‖)+f u*(u^2*‖deriv (deriv g) u‖):=by ring
    _≤(u^2* |deriv (deriv f) u|)*1+2*(K*f u)*(L*(u/A)^α)+f u*(L*(u/A)^α):=add_le_add (add_le_add (mul_le_mul_of_nonneg_left hG.1 (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hG.2.1 (by positivity) (by positivity))) (mul_le_mul_of_nonneg_left hG.2.2 hf0.le)
    _=u*(u* |deriv (deriv f) u|+(2*K+1)*L*f u*(u^(α-1)/A^α)):=by rw [←hJ];ring

theorem shortInteriorLowGenerator_density {α:ℝ}(hα:0<α)(s γ:ℝ):∃C>0,∀ᶠ A:ℝ in atTop, 1≤A ∧
    ∃h:ℝ→ℝ,Measurable h ∧ (∀u,0≤h u) ∧ IntegrableOn h (Ioi 0) ∧
      (∫u in Ioi 0,h u)≤C*shortInteriorLowBudget (α-s) γ A ∧
      ∀t,|t|≤A^(-α)→∀u>0,u*‖deriv (deriv (shortInteriorLowGeneratorSymbol α s γ A t)) u‖≤h u:=by
  obtain ⟨K,hK,hb⟩:=shortInteriorLowAmplitude_budget hα s γ
  obtain ⟨L,hL,hg⟩:=shortInteriorLowPhaseCut_jets hα
  let C:=K+(2*K+1)*L*K*2^α/α
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with A hA
  obtain ⟨hA1,hSup,hF,hI,hInt⟩:=hA
  have hA0:0<A:=by linarith
  let f:=shortInteriorLowAmplitude α s γ
  let P:=shortInteriorLowBudget (α-s) γ A
  have hP:0<P:=zero_lt_one.trans_le (le_max_left _ _)
  let E:=(2*K+1)*L*K*P/A^α
  have hE:0<E:=by unfold E;positivity
  let h:= (Ioc (0:ℝ) (2*A)).indicator (fun u=>u* |deriv (deriv f) u|+E*u^(α-1))
  have hFmeas:Measurable (fun u:ℝ=>u* |deriv (deriv f) u|+E*u^(α-1)):=by
    have hMeas:Measurable (deriv (deriv f)):=measurable_deriv _
    exact (measurable_id.mul (continuous_abs.measurable.comp hMeas)).add (measurable_const.mul (measurable_id.pow_const _))
  have hmeas:Measurable h:=hFmeas.indicator measurableSet_Ioc
  have hn:∀u,0≤h u:=by
    intro u
    by_cases hu:u∈Ioc (0:ℝ) (2*A)
    · rw [show h u=u* |deriv (deriv f) u|+E*u^(α-1) from indicator_of_mem hu _];exact add_nonneg (mul_nonneg hu.1.le (abs_nonneg _)) (mul_nonneg hE.le (Real.rpow_nonneg hu.1.le _))
    · rw [show h u=0 from indicator_of_notMem hu _]
  have hPower:IntegrableOn (fun u:ℝ=>u^(α-1)) (Ioc 0 (2*A)):=by rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity:0≤2*A)];exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI':Integrable (h) := (integrable_indicator_iff measurableSet_Ioc).2 (hI.add (hPower.const_mul E))
  have hInt':(∫u in Ioi 0,h u)≤C*P:=by
    have hSet:(Ioc (0:ℝ) (2*A))⊆Ioi 0:=fun u hu=>hu.1
    have hEq:(Ioc (0:ℝ) (2*A))∩Ioi 0=Ioc 0 (2*A):=inter_eq_left.mpr hSet
    unfold h
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,hEq]
    have H:=integral_add' hI (hPower.const_mul E)
    change (∫u in Ioc 0 (2*A),u* |deriv (deriv f) u|+E*u^(α-1))=_ at H
    rw [H,integral_const_mul]
    have hPowerInt:(∫u in Ioc 0 (2*A),u^(α-1))=(2*A)^α/α:=by rw [←intervalIntegral.integral_of_le (by positivity:0≤2*A),integral_rpow (Or.inl (by linarith:-1<α-1)),show α-1+1=α by ring,Real.zero_rpow hα.ne',sub_zero]
    rw [hPowerInt]
    have hEq':E*((2*A)^α/α)=(2*K+1)*L*K*2^α/α*P:=by unfold E;rw [Real.mul_rpow (by norm_num) hA0.le];field_simp [(Real.rpow_pos_of_pos hA0 α).ne'] <;> ring
    rw [hEq']
    unfold C
    linarith
  refine ⟨hA1,h,hmeas,hn,hI'.integrableOn,hInt',?_⟩
  intro t ht u hu
  by_cases huA:u≤2*A
  · have hU:u∈Ioc 0 (2*A):=⟨hu,huA⟩
    rw [show h u=u* |deriv (deriv f) u|+E*u^(α-1) from indicator_of_mem hU _]
    refine (shortInteriorLowGeneratorSymbol_deriv_bound hu hA0 hK.le hL.le (hF u hu) (hg A hA0 t ht u hu huA)).trans ?_
    have hCap:f u≤K*P:=hSup u ⟨hu,by linarith⟩ huA
    refine add_le_add le_rfl ?_
    calc
      _≤(2*K+1)*L*(K*P)*(u^(α-1)/A^α):=by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCap (by positivity)) (by positivity)
      _=_:=by unfold E;ring
  · have hZ:shortInteriorLowGeneratorSymbol α s γ A t=ᶠ[𝓝 u] fun _:ℝ=>0:=(eventually_gt_nhds (lt_of_not_ge huA)).mono (fun z hz=>shortInteriorLowGeneratorSymbol_zero hA0 hz.le _ _ _ _)
    rw [hZ.deriv.deriv_eq,show deriv (fun _:ℝ=>(0:ℂ))=fun _:ℝ=>0 from funext (fun x=>deriv_const x _),deriv_const,norm_zero,mul_zero]
    exact hn u

end
end R532
