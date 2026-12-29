module
public import R532.Gliding.ShortTimeEndpointYoung
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortFiniteRate (α s γ b A:ℝ):ℝ:= A^(-α*shortTimeTheta α s)*(actualLogLevel 1 A)^(1/b-γ)

theorem shortFiniteRate_power {α s γ b A:ℝ}(hA:0<A)(hb:0<b):
    shortFiniteRate α s γ b A ^ b=A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ):=by
  unfold shortFiniteRate
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _),
    ←Real.rpow_mul hA.le,←Real.rpow_mul (actualLogLevel_pos 1 _).le]
  congr 1
  congr 1
  field_simp

theorem shortFiniteRate_pos {α s γ b A:ℝ}(hA:0<A):0<shortFiniteRate α s γ b A:=
  mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos (actualLogLevel_pos 1 A) _)

theorem shortEndpoint_Holder_maximal {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)
    (E:ℝ→ℝ)(hE:Measurable E)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤E x)
    (f:GlideSchwartz){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    shortDifferenceInfinityNorm α (A^(-α)) f≤eLpNorm E (ENNReal.ofReal b) volume*
      eLpNorm (shortWeightedInput s γ f) p volume:=by
  let g:=shortWeightedInput s γ f
  unfold shortDifferenceInfinityNorm
  refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
  apply ae_of_all
  intro x
  let F:=fun y:ℝ=>E (x-y)
  have hF:Measurable F:=hE.comp (measurable_const.sub measurable_id)
  have H:=eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (μ:=volume) (fun (u:ℝ)(v:ℂ)=> (u:ℂ)*v) 1
    (f:=F) (g:=g) (p:=ENNReal.ofReal b) (q:=p) (r:=1)
    (fun _ h2=>(Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul h2) hF.aestronglyMeasurable g.continuous.aestronglyMeasurable (ae_of_all _ (fun y=>by
      rw [eNorm_mul,one_mul,←ofReal_norm,Complex.norm_real,ofReal_norm]))
  have hEq:eLpNorm F (ENNReal.ofReal b) volume=eLpNorm E (ENNReal.ofReal b) volume:=
    eLpNorm_comp_measurePreserving hE.aestronglyMeasurable ((volume:Measure ℝ).measurePreserving_sub_left x)
  have hG: AEStronglyMeasurable (fun y:ℝ=>(F y:ℂ)*g y) volume:=
    (Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable
  rw [one_mul,hEq,eLpNorm_one_eq_lintegral_eNorm hG] at H
  refine (shortDifferenceMaximal_le_convolution hα hα1 hs hs1 hb hγ hκ hA E hPos hB f x).trans ?_
  refine le_trans (le_of_eq ?_) H
  apply lintegral_congr
  intro y
  rw [eNorm_mul,←ofReal_norm ((F y:ℝ):ℂ),Complex.norm_real,Real.norm_of_nonneg (hPos (x-y))]

theorem shortFiniteEnvelope_norm {E:ℝ→ℝ}(hE:Measurable E)(hPos:∀x,0≤E x){b:ℝ}(hb:0<b)
    (hI:Integrable (fun x=>E x^b)):
    eLpNorm E (ENNReal.ofReal b) volume=ENNReal.ofReal ((∫x,E x^b)^(1/b)):=by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hE.aestronglyMeasurable,
    ENNReal.toReal_ofReal hb.le]
  have hEq:(∫⁻ x,‖E x‖ₑ^b)=(∫⁻ x,ENNReal.ofReal (E x)^b):=by
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal (hPos x)]
  rw [hEq,shortEndpoint_envelope_Lb hE hPos hb hI,ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)) (by positivity)]

theorem shortFinite_upper {α s b γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]:
    ∃C>0,∀ᶠ A:ℝ in atTop,∀f:GlideSchwartz,
      shortDifferenceFiniteNorm α (A^(-α)) b f≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)*eLpNorm (shortWeightedInput s γ f) 1 volume ∧
      shortDifferenceInfinityNorm α (A^(-α)) f≤ENNReal.ofReal (C*shortFiniteRate α s γ b A)*eLpNorm (shortWeightedInput s γ f) p volume:=by
  obtain ⟨C,hC,hEnv⟩:=shortTime_finite_kernel_envelope hα hα1 hs hs1 hb hγ hκ
  have hb0:0<b:=zero_lt_one.trans_le hb
  have hC':0<C^(1/b):=Real.rpow_pos_of_pos hC _
  refine ⟨C^(1/b),hC',?_⟩
  filter_upwards [hEnv,eventually_ge_atTop (1:ℝ)] with A hEnv hA
  obtain ⟨E,hE,hPos,hI,hBound,hK⟩:=hEnv
  have hA0:0<A:=zero_lt_one.trans_le hA
  let R:=shortFiniteRate α s γ b A
  have hR:0<R:=shortFiniteRate_pos hA0
  have hRate:R^b=A^(-α*shortTimeTheta α s*b)*(actualLogLevel 1 A)^(1-b*γ):=shortFiniteRate_power hA0 hb0
  have hEpow:ENNReal.ofReal (∫x,E x^b)≤ENNReal.ofReal ((C^(1/b)*R)^b):=ENNReal.ofReal_le_ofReal (hBound.trans_eq (by
    rw [Real.mul_rpow (by positivity) hR.le,←Real.rpow_mul hC.le,one_div_mul_cancel hb0.ne',Real.rpow_one,hRate];ring))
  have hRoot:ENNReal.ofReal ((C^(1/b)*R)^b)^(1/b)=ENNReal.ofReal (C^(1/b)*R):=by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity:0≤C^(1/b)*R) _) (by positivity),
      ←Real.rpow_mul (by positivity:0≤C^(1/b)*R),show b*(1/b)=1 by field_simp,Real.rpow_one]
  have hEn:eLpNorm E (ENNReal.ofReal b) volume≤ENNReal.ofReal (C^(1/b)*R):=by
    rw [shortFiniteEnvelope_norm hE hPos hb0 hI]
    have H:=ENNReal.rpow_le_rpow hEpow (by positivity:0≤1/b)
    rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (hPos x) _)) (by positivity),hRoot] at H
    exact H
  intro f
  constructor
  · unfold shortDifferenceFiniteNorm
    obtain H:=shortEndpoint_Young_maximal hα hα1 hs hs1 hb hγ hκ hA E hE hPos hK f
    rw [shortEndpoint_envelope_Lb hE hPos hb0 hI] at H
    have H':=(ENNReal.rpow_le_rpow (H.trans (mul_le_mul_of_nonneg_right hEpow (by positivity))) (by positivity:0≤1/b))
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),hRoot,←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at H'
  · exact (shortEndpoint_Holder_maximal hα hα1 hs hs1 hb hγ hκ hA E hE hPos hK f).trans
      (mul_le_mul_of_nonneg_right hEn (by positivity))

end
end R532
