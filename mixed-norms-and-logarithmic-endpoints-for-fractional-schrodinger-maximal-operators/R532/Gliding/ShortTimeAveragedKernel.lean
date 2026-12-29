module
public import R532.Gliding.ShortTimeAverageBump

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def shortAverageNormalized (α s γ A y:ℝ):ℂ:=
  (actualBesselWeight s γ 0 0 A |y|:ℂ)*shortAveragePhase (|y|^α)

theorem shortAveragePhase_continuous:Continuous shortAveragePhase:=by
  have H:shortAveragePhase=fun v=>(𝓕 shortTimeBumpSchwartz) (-v/(2*Real.pi)):=funext shortAveragePhase_fourier
  rw [H]
  exact (𝓕 shortTimeBumpSchwartz).continuous.comp (by fun_prop)

theorem shortAverageNormalized_integrable {α s:ℝ}(hα:0<α)(hs:0<s)(hs1:s<1)(γ:ℝ):
    ∃C>0,∀A≥1,Integrable (shortAverageNormalized α s γ A) ∧ (∫y,‖shortAverageNormalized α s γ A y‖)≤C:=by
  let ε:=(1-s)/2
  have hε:0<ε:=by unfold ε;linarith
  obtain ⟨n,hn⟩:=exists_nat_gt ((2+s+ε)/α)
  have hn':1< s-ε+α*(n:ℝ):=by
    have H:2+s+ε<(n:ℝ)*α:=(div_lt_iff₀ hα).mp hn
    nlinarith only [H,hs]
  obtain ⟨B,hB,hW⟩:=actualBesselWeight_envelope hs hε γ 0 0
  obtain ⟨D,hD,hPhase⟩:=shortAveragePhase_power_decay n
  let G:ℝ→ℝ:=(Ioc (0:ℝ) 1).indicator (fun y=>B*y^(-s-ε))+
    (Ioi (1:ℝ)).indicator (fun y=>B*D*y^(-s+ε-α*(n:ℝ)))
  have hG1:IntegrableOn (fun y:ℝ=>B*y^(-s-ε)) (Ioc 0 1):=
    (intervalIntegral.intervalIntegrable_rpow' (r:= -s-ε) (a:=0) (b:=1) (by unfold ε;linarith)).1.const_mul B
  have hG2:IntegrableOn (fun y:ℝ=>B*D*y^(-s+ε-α*(n:ℝ))) (Ioi 1):=
    (integrableOn_Ioi_rpow_of_lt (a:= -s+ε-α*(n:ℝ)) (by linarith) (by norm_num)).const_mul (B*D)
  have hG:Integrable G:=(hG1.integrable_indicator measurableSet_Ioc).add (hG2.integrable_indicator measurableSet_Ioi)
  have hGpos:∀y,0≤G y:=by
    intro y
    unfold G
    rw [Pi.add_apply]
    apply add_nonneg
    · by_cases h:y∈Ioc (0:ℝ) 1
      · rw [indicator_of_mem h];exact mul_nonneg hB.le (Real.rpow_nonneg h.1.le _)
      · rw [indicator_of_notMem h]
    · by_cases h:y∈Ioi (1:ℝ)
      · rw [indicator_of_mem h];exact mul_nonneg (mul_nonneg hB.le hD.le) (Real.rpow_nonneg (zero_le_one.trans h.le) _)
      · rw [indicator_of_notMem h]
  let F:=fun y=>G y+G (-y)
  have hF:Integrable F:=hG.add ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable hG)
  let C:=1+(∫y,F y)
  have hC:0<C:=by unfold C;have H:0≤∫y,F y:=integral_nonneg (fun y=>add_nonneg (hGpos y) (hGpos (-y)));linarith
  refine ⟨C,hC,fun A hA=>?_⟩
  have hN:Continuous (shortAverageNormalized α s γ A):=by
    unfold shortAverageNormalized
    exact (Complex.continuous_ofReal.comp ((actualBesselWeight_smooth s γ 0 0 A).continuous.comp continuous_abs)).mul
      (shortAveragePhase_continuous.comp ((Real.continuous_rpow_const hα.le).comp continuous_abs))
  have HB(y:ℝ)(hy:0<y):‖shortAverageNormalized α s γ A y‖≤G y:=by
    have hWpos:=actualBesselWeight_pos s γ 0 0 A y
    unfold shortAverageNormalized
    rw [abs_of_pos hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg hWpos.le]
    by_cases h:y≤1
    · unfold G
      rw [Pi.add_apply,indicator_of_mem (show y∈Ioc 0 1 from ⟨hy,h⟩),indicator_of_notMem (show y∉Ioi 1 from not_lt_of_ge h),add_zero]
      exact (mul_le_mul ((hW A hA y hy).1 h) (shortAveragePhase_norm_le_one _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    · have h1:1≤y:=le_of_not_ge h
      unfold G
      rw [Pi.add_apply,indicator_of_notMem (show y∉Ioc 0 1 from fun H=>h H.2),indicator_of_mem (show y∈Ioi 1 from lt_of_not_ge h),zero_add]
      have hY:1≤ |y^α|:=by rw [abs_of_nonneg (Real.rpow_nonneg hy.le _)];exact Real.one_le_rpow h1 hα.le
      have H:=hPhase (y^α) hY
      rw [abs_of_nonneg (Real.rpow_nonneg hy.le _),←Real.rpow_natCast,←Real.rpow_mul hy.le] at H
      refine (mul_le_mul ((hW A hA y hy).2 h1) H (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.rpow_sub hy]
      ring
  have hV:∀ᵐ y∂volume,‖shortAverageNormalized α s γ A y‖≤F y:=by
    filter_upwards [(volume:Measure ℝ).ae_ne (0:ℝ)] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · have H:shortAverageNormalized α s γ A y=shortAverageNormalized α s γ A (-y):=by simp [shortAverageNormalized]
      rw [H]
      exact (HB (-y) (neg_pos.mpr h)).trans (le_add_of_nonneg_left (hGpos y))
    · exact (HB y h).trans (le_add_of_nonneg_right (hGpos (-y)))
  have hInt:Integrable (shortAverageNormalized α s γ A):=hF.mono' hN.aestronglyMeasurable hV
  refine ⟨hInt,?_⟩
  exact (integral_mono_ae hInt.norm hF hV).trans (by unfold C;linarith)

def shortAvgAmplitude (α s γ A ξ:ℝ):ℂ:=
  ((actualJapanese ξ^(-s)/actualLogWeight γ 0 0 ξ:ℝ):ℂ)*shortAveragePhase (A^(-α)*|ξ|^α)

theorem shortAvgAmplitude_scale {α s γ A:ℝ}(hA:1≤A)(y:ℝ):
    shortAvgAmplitude α s γ A (A*y)=
      ((A^(-s)/actualLogWeight γ 0 0 A:ℝ):ℂ)*shortAverageNormalized α s γ A y:=by
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hY:0<actualJapanese (A*|y|):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have H:actualJapanese (A*y)=actualJapanese (A*|y|) ∧ actualLogWeight γ 0 0 (A*y)=actualLogWeight γ 0 0 (A*|y|):=by
    rcases le_total 0 y with h|h
    · simp [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,actualJapanese_even,actualLogWeight_even]
      exact ⟨rfl,rfl⟩
  unfold shortAvgAmplitude shortAverageNormalized
  rw [H.1,H.2,abs_mul,abs_of_pos hA0,Real.mul_rpow hA0.le (abs_nonneg y),←mul_assoc,←Real.rpow_add hA0,neg_add_cancel,Real.rpow_zero,one_mul,
    actualBesselWeight_exact s γ 0 0 hA,Real.div_rpow hY.le hA0.le,Real.rpow_neg hA0.le s]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (actualLogWeight_pos γ 0 0 A).ne',
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hA0 s).ne']

theorem shortAvgAmplitude_integrable {α s:ℝ}(hα:0<α)(hs:0<s)(hs1:s<1)(γ:ℝ):
    ∃C>0,∀A≥1,Integrable (shortAvgAmplitude α s γ A) ∧
      (∫ξ,‖shortAvgAmplitude α s γ A ξ‖)≤C*A^(1-s)/actualLogWeight γ 0 0 A:=by
  obtain ⟨C,hC,hN⟩:=shortAverageNormalized_integrable hα hs hs1 γ
  refine ⟨C,hC,fun A hA=>?_⟩
  have hA0:0<A:=zero_lt_one.trans_le hA
  let c:=A^(-s)/actualLogWeight γ 0 0 A
  have hc:0<c:=div_pos (Real.rpow_pos_of_pos hA0 _) (actualLogWeight_pos γ 0 0 A)
  have H:shortAvgAmplitude α s γ A=fun ξ=>(c:ℂ)*shortAverageNormalized α s γ A (ξ/A):=by
    funext ξ
    have HH:=shortAvgAmplitude_scale (α:=α) (s:=s) (γ:=γ) hA (ξ/A)
    rwa [show A*(ξ/A)=ξ by field_simp] at HH
  have hInt:Integrable (shortAvgAmplitude α s γ A):=by
    rw [H]
    exact (((hN A hA).1.comp_div hA0.ne').const_mul (c:ℂ))
  refine ⟨hInt,?_⟩
  rw [H]
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  rw [integral_const_mul,show (fun ξ=>‖shortAverageNormalized α s γ A (ξ/A)‖)=fun ξ=>‖shortAverageNormalized α s γ A (A⁻¹*ξ)‖ by funext ξ;rw [div_eq_inv_mul],
    Measure.integral_comp_inv_mul_left (fun y=>‖shortAverageNormalized α s γ A y‖) A,abs_of_pos hA0,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN A hA).2 hA0.le) hc.le).trans_eq ?_
  unfold c
  rw [show 1-s= -s+1 by ring,Real.rpow_add hA0,Real.rpow_one]
  ring

def shortAvgKernel (α s γ A x:ℝ):ℂ:=(∫ξ,shortAvgAmplitude α s γ A ξ*actualPhaseExp (fun ξ=>x*ξ) ξ)/(2*(Real.pi:ℂ))

theorem shortAvgKernel_bound {α s:ℝ}(hα:0<α)(hs:0<s)(hs1:s<1)(γ:ℝ):
    ∃C>0,∀A≥1,∀x:ℝ,‖shortAvgKernel α s γ A x‖≤C*A^(1-s)/(actualLogLevel 1 A)^γ:=by
  obtain ⟨C,hC,hB⟩:=shortAvgAmplitude_integrable hα hs hs1 γ
  refine ⟨C/(2*Real.pi),by positivity,fun A hA x=>?_⟩
  unfold shortAvgKernel
  rw [norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have H:=norm_integral_le_integral_norm (μ:=volume) (fun ξ=>shortAvgAmplitude α s γ A ξ*actualPhaseExp (fun ξ=>x*ξ) ξ)
  simp_rw [norm_mul,actualPhaseExp_norm,mul_one] at H
  have HA:=(hB A hA).2
  unfold actualLogWeight at HA
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one] at HA
  exact (div_le_div_of_nonneg_right (H.trans HA) (by positivity)).trans_eq (by ring)

end
end R532
