module
public import R532.OtherEdge.CZLayer

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem lpMagnitude_Lp_power {s p:ℝ}(hs:0<s)(hp:1<p)(hp2:p<2):
    ∃C>0,∀(I:Finset ℕ){f:ℝ→ℂ},Continuous f→Integrable f→MemLp f 2→
      (∫⁻x,ENNReal.ofReal (lpMagnitude s I f x^p))≤ENNReal.ofReal C*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  obtain ⟨A,hA,H⟩:=lpDistribution_clip hs
  let D:=A*(1/(p-1)+(1/p+1/(2-p)))
  have hD:0<D:=by unfold D;positivity [sub_pos.mpr hp,sub_pos.mpr hp2]
  let C:=4^p*p*D
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro I f hf hI h2
  let M:=lpMagnitude s I f
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F:=fun t:ℝ=>∫⁻x in {x:ℝ|t<‖f x‖},ENNReal.ofReal ‖f x‖
  let G:=fun t:ℝ=>∫⁻x,ENNReal.ofReal ((min t ‖f x‖)^2)
  let W:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  have hFm:Measurable F:=by
    let B:=fun z:ℝ×ℝ=>({z:ℝ×ℝ|z.1<‖f z.2‖}).indicator (fun z=>ENNReal.ofReal ‖f z.2‖) z
    have hm:Measurable B:=((hf.measurable.comp measurable_snd).norm.ennreal_ofReal).indicator (measurableSet_lt measurable_fst (hf.measurable.comp measurable_snd).norm)
    have he:F=fun t=>∫⁻x,B (t,x):=by
      funext t
      unfold F
      rw [←lintegral_indicator (measurableSet_lt measurable_const hf.norm.measurable)]
      apply lintegral_congr
      intro x
      by_cases h:t<‖f x‖ <;> simp [B,h]
    rw [he]
    exact hm.lintegral_prod_right'
  have hGm:Measurable G:=((measurable_fst.min (hf.measurable.comp measurable_snd).norm).pow_const (2:ℕ)).ennreal_ofReal.lintegral_prod_right'
  have hDist:(∫⁻t,ENNReal.ofReal (t^(p-1))*volume {x:ℝ|4*t<M x}∂μ)≤ENNReal.ofReal D*W:=by
    have hCompose:(∫⁻t,ENNReal.ofReal (t^(p-1))*volume {x:ℝ|4*t<M x}∂μ)≤
        ∫⁻t,ENNReal.ofReal A*(ENNReal.ofReal (t^(p-2))*F t+ENNReal.ofReal (t^(p-3))*G t)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have h:=mul_le_mul_right (H I hf hI h2 t ht) (ENNReal.ofReal (t^(p-1)))
      change ENNReal.ofReal (t^(p-1))*volume {x:ℝ|4*t<M x}≤
        ENNReal.ofReal (t^(p-1))*(ENNReal.ofReal (A/t)*F t+ENNReal.ofReal (A/t^2)*G t) at h
      rw [mul_add,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ←ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)] at h
      have h1:t^(p-1)*(A/t)=A*t^(p-2):=by
        calc
          _=A*(t^(p-1)/t):=by ring
          _=_:=by rw [show t^(p-1)/t=t^(p-1)/t^(1:ℝ) from by rw [Real.rpow_one],←Real.rpow_sub ht,show p-1-1=p-2 by ring]
      have h2':t^(p-1)*(A/t^2)=A*t^(p-3):=by
        calc
          _=A*(t^(p-1)/t^2):=by ring
          _=_:=by rw [←Real.rpow_natCast,←Real.rpow_sub ht,show p-1-(2:ℕ)=p-3 by ring]
      rw [h1,h2',ENNReal.ofReal_mul hA.le,ENNReal.ofReal_mul hA.le,mul_assoc,mul_assoc,←mul_add] at h
      exact h
    refine hCompose.trans_eq ?_
    have hM1:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))*F t):=(measurable_id.pow_const _).ennreal_ofReal.mul hFm
    have hM2:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-3))*G t):=(measurable_id.pow_const _).ennreal_ofReal.mul hGm
    have hM12:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))*F t+ENNReal.ofReal (t^(p-3))*G t):=hM1.add hM2
    rw [lintegral_const_mul _ hM12,lintegral_add_left hM1]
    change ENNReal.ofReal A*((∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-2))*F t)+(∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-3))*G t))=_
    rw [excessLayer hf.measurable hp,clipLayer hf.measurable hp hp2,←add_mul,
      ←ENNReal.ofReal_add (by positivity [sub_pos.mpr hp]) (by positivity [sub_pos.mpr hp2]),←mul_assoc,←ENNReal.ofReal_mul hA.le]
  let b:=fun x=>M x/4
  have hb:Measurable b:=(lpMagnitude_measurable hs I hf.measurable).div_const _
  have hbn:∀x,0≤b x:=fun x=>div_nonneg (lpMagnitude_nonneg _ _ _ _) (by norm_num)
  have hLayer:=layerWeighted hb hbn (w:=fun _=>1) measurable_const (p:=p) (by linarith)
  have hTail (t:ℝ):(∫⁻x in {x|t<b x},(1:ℝ≥0∞))=volume {x:ℝ|4*t<M x}:=by
    rw [lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    congr 1
    ext x
    change (t<M x/4)↔4*t<M x
    rw [lt_div_iff₀ (by norm_num:0<(4:ℝ)),mul_comm]
  simp only [hTail,one_mul] at hLayer
  rw [hLayer] at hDist
  have hScale:(∫⁻x,ENNReal.ofReal (b x^p))=ENNReal.ofReal (1/4^p)*(∫⁻x,ENNReal.ofReal (M x^p)):=by
    unfold b
    have hpow(x:ℝ):(M x/4)^p=M x^p/(4:ℝ)^p:=Real.div_rpow (lpMagnitude_nonneg s I f x) (by norm_num:0≤(4:ℝ)) p
    simp_rw [hpow]
    have he(x:ℝ):ENNReal.ofReal (M x^p/(4:ℝ)^p)=ENNReal.ofReal (1/(4:ℝ)^p)*ENNReal.ofReal (M x^p):=by
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1;ring
    simp_rw [he]
    have hm:Measurable (fun x:ℝ=>ENNReal.ofReal (M x^p)):=(lpMagnitude_measurable hs I hf.measurable).pow_const p |>.ennreal_ofReal
    rw [lintegral_const_mul _ hm]
  rw [hScale] at hDist
  have h:=mul_le_mul_right hDist (ENNReal.ofReal (4^p*p))
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    show 4^p*p*(1/p)*(1/4^p)=1 by field_simp,ENNReal.ofReal_one,one_mul,
    ←mul_assoc,←ENNReal.ofReal_mul (by positivity)] at h
  exact h

theorem weightedLP_actual {s p:ℝ}(hs:0<s)(hp:1<p)(hp2:p<2):
    ∃C>0,∀(I:Finset ℕ)(f:GlideSchwartz),
      eLpNorm (lpMagnitude s I f) (ENNReal.ofReal p) volume≤
        ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume:=by
  obtain ⟨A,hA,H⟩:=lpMagnitude_Lp_power hs hp hp2
  have hp0:0<p:=by linarith
  refine ⟨A^(1/p),Real.rpow_pos_of_pos hA _,?_⟩
  intro I f
  have h2:MemLp (f:ℝ→ℂ) 2:=f.memLp 2 (by norm_num) volume
  have h:=H I f.continuous f.integrable h2
  have h' := ENNReal.rpow_le_rpow h (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg hA.le (by positivity)] at h'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top
    (lpMagnitude_measurable hs I f.continuous.measurable).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal p≠0) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hE(x:ℝ):‖lpMagnitude s I f x‖ₑ^p=ENNReal.ofReal (lpMagnitude s I f x^p):=by
    rw [←ofReal_norm,Real.norm_of_nonneg (lpMagnitude_nonneg _ _ _ _),ENNReal.ofReal_rpow_of_nonneg (lpMagnitude_nonneg _ _ _ _) hp0.le]
  have hF(x:ℝ):‖f x‖ₑ^p=ENNReal.ofReal (‖f x‖^p):=by rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  simp_rw [hE,hF]
  exact h'

end
end R532.OtherEdge
