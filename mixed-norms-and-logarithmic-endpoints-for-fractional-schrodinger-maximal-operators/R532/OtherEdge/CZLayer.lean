module
public import R532.OtherEdge.CZClip
public import R532.CFJLZ36.WeightedLayer

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem clipLayer_scalar {p a:ℝ}(hp:1<p)(hp2:p<2)(ha:0≤a):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t a)^2))=
      ENNReal.ofReal (1/p+1/(2-p))*ENNReal.ofReal (a^p):=by
  rcases ha.eq_or_lt with h|ha0
  · subst a
    have h0:(∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t 0)^2))=0:=by
      rw [←lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      rw [min_eq_right ht.le,zero_pow (by norm_num),ENNReal.ofReal_zero,mul_zero]
    rw [h0,Real.zero_rpow (by linarith: p≠0),ENNReal.ofReal_zero,mul_zero]
  have hUnion:Ioi (0:ℝ)=Ioc 0 a∪Ioi a:=(Ioc_union_Ioi_eq_Ioi ha0.le).symm
  have hDis:Disjoint (Ioc (0:ℝ) a) (Ioi a):=Ioc_disjoint_Ioi le_rfl
  rw [hUnion,lintegral_union measurableSet_Ioi hDis]
  have hLow:(∫⁻t in Ioc (0:ℝ) a,ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t a)^2))=
      ENNReal.ofReal (a^p/p):=by
    have HH:=R17.truncated_power_integral (p:=p+1) (by linarith) ha0.le
    rw [show p+1-2=p-1 by ring,show p+1-1=p by ring] at HH
    refine (lintegral_congr_ae ?_).trans HH
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [min_eq_left ht.2,←ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      ←Real.rpow_natCast,←Real.rpow_add ht.1,show p-3+(2:ℕ)=p-1 by ring]
  have hHigh:(∫⁻t in Ioi a,ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t a)^2))=
      ENNReal.ofReal (a^p/(2-p)):=by
    have hH:(∫⁻t in Ioi a,ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t a)^2))=
        ∫⁻t in Ioi a,ENNReal.ofReal (t^(p-3))*ENNReal.ofReal (a^2):=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      rw [min_eq_right ht.le]
    have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-3))):=(measurable_id.pow_const _).ennreal_ofReal
    rw [hH,lintegral_mul_const _ hm]
    have H:=tailPower_exact (v:=3-p) (by linarith) ha0
    rw [show -(3-p)=p-3 by ring,show 1-(3-p)=p-2 by ring,show 3-p-1=2-p by ring] at H
    rw [H,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_eq_mul_div,←Real.rpow_natCast,←Real.rpow_add ha0,show p-2+(2:ℕ)=p by ring]
  rw [hLow,hHigh,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem clipLayer {f:ℝ→ℂ}(hf:Measurable f){p:ℝ}(hp:1<p)(hp2:p<2):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-3))*(∫⁻x,ENNReal.ofReal ((min t ‖f x‖)^2)))=
      ENNReal.ofReal (1/p+1/(2-p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let F:=fun t x:ℝ=>ENNReal.ofReal (t^(p-3))*ENNReal.ofReal ((min t ‖f x‖)^2)
  have hF:Measurable (fun z:ℝ×ℝ=>F z.1 z.2):=
    (measurable_fst.pow_const _).ennreal_ofReal.mul ((measurable_fst.min (hf.comp measurable_snd).norm).pow_const (2:ℕ)).ennreal_ofReal
  have hEq(t:ℝ):(∫⁻x,F t x)=ENNReal.ofReal (t^(p-3))*(∫⁻x,ENNReal.ofReal ((min t ‖f x‖)^2)):=by
    unfold F
    rw [lintegral_const_mul _ ((measurable_const.min hf.norm).pow_const (2:ℕ)).ennreal_ofReal]
  simp_rw [←hEq]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [F,clipLayer_scalar hp hp2 (norm_nonneg _)]
  rw [lintegral_const_mul _ (hf.norm.pow_const p).ennreal_ofReal]

theorem excessLayer {f:ℝ→ℂ}(hf:Measurable f){p:ℝ}(hp:1<p):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-2))*(∫⁻x in {x:ℝ|t<‖f x‖},ENNReal.ofReal ‖f x‖))=
      ENNReal.ofReal (1/(p-1))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have H:=layerWeighted hf.norm (fun x=>norm_nonneg (f x)) hf.norm.ennreal_ofReal (p:=p-1) (by linarith)
  rw [show p-1-1=p-2 by ring] at H
  refine H.trans ?_
  congr 1
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  by_cases h:‖f x‖=0
  · rw [h,zero_mul,Real.zero_rpow (by linarith: p≠0)]
  · calc
      _=‖f x‖^(1:ℝ)*‖f x‖^(p-1):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)),show 1+(p-1)=p by ring]

end
end R532.OtherEdge
