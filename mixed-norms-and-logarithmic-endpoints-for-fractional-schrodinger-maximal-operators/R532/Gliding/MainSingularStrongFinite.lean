module
public import R532.Gliding.MainSingularEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularNear_measurable (α s γ:ℝ):Measurable (mainSingularNear α s γ):=
  (shortTimeFiniteEnvelope_measurable α s 0 γ 1 zero_le_one).1

theorem mainSingularNear_nonneg (α s γ x:ℝ):0≤mainSingularNear α s γ x:=shortTimeNearEnvelope_nonneg zero_lt_one x

theorem mainSingular_critical_envelope {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    ∃E:ℝ→ℝ,Measurable E ∧ (∀x,0≤E x) ∧ Integrable (fun x=>E x^b) ∧
      ∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x‖≤E x:=by
  obtain ⟨A,hA,C,hC,hK⟩:=mainSingular_kernel_majorant (γ:=γ) hα hα1 hs hs1
  have hb0:0<b:=zero_lt_one.trans_le hb
  let N:=mainSingularNear α s γ
  let F:=mainSingularFar α C
  let E:=fun x=>A*N x+F x
  have hN:∀x,0≤N x:=mainSingularNear_nonneg α s γ
  have hF:∀x,0≤F x:=mainSingularFar_nonneg α hC.le
  have hE:∀x,0≤E x:=fun x=>add_nonneg (mul_nonneg hA.le (hN x)) (hF x)
  have hmN:Measurable N:=mainSingularNear_measurable α s γ
  have hmF:Measurable F:=mainSingularFar_measurable α C
  have hmE:Measurable E:=(measurable_const.mul hmN).add hmF
  have hI:Integrable (fun x=>N x^b):=shortTimeNearEnvelope_integrable_all le_rfl hb0 hγ hκ
  have hJ:Integrable (fun x=>F x^b):=mainSingularFar_power_integrable hα hC.le hb
  have hMem (g:ℝ→ℝ)(hg:Measurable g)(hPos:∀x,0≤g x)(hG:Integrable (fun x=>g x^b)):
      MemLp g (ENNReal.ofReal b) volume:=by
    apply (integrable_norm_rpow_iff hg.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hb0.le]
    exact hG.congr (ae_of_all _ (fun x=>by change g x^b=‖g x‖^b;rw [Real.norm_of_nonneg (hPos x)]))
  have hME:MemLp E (ENNReal.ofReal b) volume:=(hMem N hmN hN hI |>.const_mul A).add (hMem F hmF hF hJ)
  have hI':Integrable (fun x=>E x^b):=by
    have H:Integrable (fun x=>‖E x‖^(ENNReal.ofReal b).toReal):=(integrable_norm_rpow_iff hmE.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).mpr hME
    rw [ENNReal.toReal_ofReal hb0.le] at H
    exact H.congr (ae_of_all _ (fun x=>by dsimp only;rw [Real.norm_of_nonneg (hE x)]))
  exact ⟨E,hmE,hE,hI',hK⟩

theorem mainSingular_output_upper {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b):
    mainSingularStrongBound α s γ 1 (ENNReal.ofReal b) univ:=by
  obtain ⟨E,hE,hPos,hI,hK⟩:=mainSingular_critical_envelope hα hα1 hs hs1 hb hγ hκ
  have hb0:0<b:=zero_lt_one.trans_le hb
  let C:ℝ:=(∫x,E x^b)^(1/b)+1
  have hInt:0≤∫x,E x^b:=integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro f
  rw [mainSingularStrongNorm_finite hα hs γ hb0,Measure.restrict_univ]
  let G:=fun x:ℝ=>‖f x‖ₑ
  let D:=fun x:ℝ=>ENNReal.ofReal (E x)
  have hDG:Measurable D:=ENNReal.continuous_ofReal.measurable.comp hE
  have hG:Measurable G:=f.continuous.measurable.eNorm
  have H:(∫⁻ x,(actualEndpointMaximal α s γ 0 0 f x)^b)≤(∫⁻ x,D x^b)*(∫⁻ y,G y)^b:=
    (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (mainSingular_maximal_convolution_bound hα hα1 hs hs1 hb hκ (Or.inr hγ) E hPos hK f x) hb0.le)).trans
      (shortEndpoint_Young_power hDG hG hb)
  have HH:=ENNReal.rpow_le_rpow H (by positivity:0≤1/b)
  rw [show (∫⁻ x,D x^b)=ENNReal.ofReal (∫x,E x^b) from shortEndpoint_envelope_Lb hE hPos hb0 hI,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg hInt (by positivity),
    ←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one,←eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable] at HH
  exact HH.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) (by positivity))

theorem mainSingular_input_upper {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    mainSingularStrongBound α s γ p ∞ univ:=by
  obtain ⟨E,hE,hPos,hI,hK⟩:=mainSingular_critical_envelope hα hα1 hs hs1 hb hγ hκ
  have hb0:0<b:=zero_lt_one.trans_le hb
  let C:ℝ:=(∫x,E x^b)^(1/b)+1
  have hInt:0≤∫x,E x^b:=integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro f
  rw [mainSingularStrongNorm_infty hα hs γ,Measure.restrict_univ]
  refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
  apply ae_of_all
  intro x
  let F:=fun y:ℝ=>E (x-y)
  have hF:Measurable F:=hE.comp (measurable_const.sub measurable_id)
  have H:=eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ:=volume) (fun (u:ℝ)(v:ℂ)=> (u:ℂ)*v) 1
    (f:=F) (g:=f) (p:=ENNReal.ofReal b) (q:=p) (r:=1)
    (fun _ h2=>(Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul h2) hF.aestronglyMeasurable f.continuous.aestronglyMeasurable (ae_of_all _ (fun y=>by
      rw [eNorm_mul,one_mul,←ofReal_norm,Complex.norm_real,ofReal_norm]))
  have hEq:eLpNorm F (ENNReal.ofReal b) volume=eLpNorm E (ENNReal.ofReal b) volume:=
    eLpNorm_comp_measurePreserving hE.aestronglyMeasurable ((volume:Measure ℝ).measurePreserving_sub_left x)
  have hG: AEStronglyMeasurable (fun y:ℝ=>(F y:ℂ)*f y) volume:=
    (Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable
  rw [one_mul,hEq,eLpNorm_one_eq_lintegral_eNorm hG,shortFiniteEnvelope_norm hE hPos hb0 hI] at H
  refine (mainSingular_maximal_convolution_bound hα hα1 hs hs1 hb hκ (Or.inr hγ) E hPos hK f x).trans ?_
  have HH: (∫⁻ y,ENNReal.ofReal (E (x-y))*‖f y‖ₑ)=(∫⁻ y,‖(F y:ℂ)*f y‖ₑ):=by
    apply lintegral_congr
    intro y
    rw [eNorm_mul,←ofReal_norm ((F y:ℝ):ℂ),Complex.norm_real,Real.norm_of_nonneg (hPos (x-y))]
  rw [HH]
  exact H.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) (by positivity))

end
end R532
