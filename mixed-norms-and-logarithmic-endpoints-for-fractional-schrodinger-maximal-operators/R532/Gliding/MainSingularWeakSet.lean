module
public import R532.Gliding.MainSingularWeakNear

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularFar_bounded {α C:ℝ}(hα:0<α)(hC:0≤C)(x:ℝ):mainSingularFar α C x≤C:=by
  unfold mainSingularFar
  exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by linarith))

theorem mainSingularFar_set_bound {α C a:ℝ}(hα:0<α)(hC:0≤C)(ha:0<a)(ha1:a≤1)
    {U:Set ℝ}(hU:MeasurableSet U)(hU0:0<volume U)(hUfin:volume U<∞)(y:ℝ):
    (∫⁻ x in U,ENNReal.ofReal (mainSingularFar α C (x-y)))≤
      ENNReal.ofReal ((max C (∫x,mainSingularFar α C x))*(volume.real U)^a):=by
  let m:=volume.real U
  have hm:0<m:=ENNReal.toReal_pos hU0.ne' hUfin.ne
  let F:=mainSingularFar α C
  have hF:Measurable (fun z=>ENNReal.ofReal (F z)):=ENNReal.continuous_ofReal.measurable.comp (mainSingularFar_measurable α C)
  have hI:Integrable F:=by simpa only [Real.rpow_one] using mainSingularFar_power_integrable hα hC (b:=1) le_rfl
  have hPos:∀x,0≤F x:=mainSingularFar_nonneg α hC
  have hV:0≤∫x,F x:=integral_nonneg hPos
  let K:=max C (∫x,F x)
  have hK:0≤K:=hC.trans (le_max_left _ _)
  by_cases H:m≤1
  · have hBound:(∫⁻ x in U,ENNReal.ofReal (F (x-y)))≤∫⁻ _x:ℝ in U,ENNReal.ofReal C:=
      lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal (mainSingularFar_bounded hα hC (x-y)))
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,←ENNReal.ofReal_toReal hUfin.ne,←ENNReal.ofReal_mul hC] at hBound
    refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hM:m≤m^a:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm H ha1
    exact mul_le_mul (le_max_left _ _) hM hm.le hK
  · have hBound:(∫⁻ x in U,ENNReal.ofReal (F (x-y)))≤ENNReal.ofReal (∫x,F x):=by
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
      rw [shortLIntegral_translate _ hF y,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hPos)]
    have hM:1≤m^a:=Real.one_le_rpow (le_of_not_ge H) ha.le
    refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _≤K:=le_max_right _ _
      _=K*1:=by rw [mul_one]
      _≤_:=mul_le_mul_of_nonneg_left hM hK

theorem mainSingularWeak_kernel_set {α s γ b:ℝ}(hα:0<α)(hb:1<b)(hγ:0≤γ)(hκ:actualKernelKappa α s=1/b)
    {A C:ℝ}(hA:0<A)(hC:0<C):
    ∃D>0,∀U:Set ℝ,MeasurableSet U→0<volume U→volume U<∞→∀y:ℝ,
      (∫⁻ x in U,ENNReal.ofReal (A*mainSingularNear α s γ (x-y)+mainSingularFar α C (x-y)))≤
        ENNReal.ofReal (D*(volume.real U)^(1-1/b)):=by
  let K:=max C (∫x,mainSingularFar α C x)
  let c:=2/(1-1/b)+1
  have hκ0:0<1/b:=one_div_pos.mpr (zero_lt_one.trans hb)
  have hκ1:1/b<1:=(div_lt_one (zero_lt_one.trans hb)).mpr hb
  have hc:0<c:=by unfold c;positivity
  have hK:0<K:=hC.trans_le (le_max_left _ _)
  refine ⟨A*c+K,by positivity,?_⟩
  intro U hU hU0 hUfin y
  let m:=volume.real U
  have hm:0<m:=ENNReal.toReal_pos hU0.ne' hUfin.ne
  let P:=fun x=>ENNReal.ofReal (mainSingularNear α s γ (x-y))
  let Q:=fun x=>ENNReal.ofReal (mainSingularFar α C (x-y))
  have hPm:Measurable P:=ENNReal.continuous_ofReal.measurable.comp ((mainSingularNear_measurable α s γ).comp (measurable_id.sub measurable_const))
  have hQm:Measurable Q:=ENNReal.continuous_ofReal.measurable.comp ((mainSingularFar_measurable α C).comp (measurable_id.sub measurable_const))
  have hEq:∀x,ENNReal.ofReal (A*mainSingularNear α s γ (x-y)+mainSingularFar α C (x-y))=ENNReal.ofReal A*P x+Q x:=by
    intro x
    rw [ENNReal.ofReal_add (mul_nonneg hA.le (mainSingularNear_nonneg α s γ _)) (mainSingularFar_nonneg α hC.le _),ENNReal.ofReal_mul hA.le]
  simp_rw [hEq]
  have hAP:Measurable (fun x=>ENNReal.ofReal A*P x):=measurable_const.mul hPm
  rw [lintegral_add_left hAP,lintegral_const_mul _ hPm]
  have H:=mainSingularNear_set_bound hb hγ hκ hU hU0 hUfin y
  have H':=mainSingularFar_set_bound hα hC.le (a:=1-1/b) (by linarith) (by linarith) hU hU0 hUfin y
  refine (add_le_add (mul_le_mul_of_nonneg_left H (by positivity)) H').trans_eq ?_
  change ENNReal.ofReal A*ENNReal.ofReal (c*m^(1-1/b))+ENNReal.ofReal (K*m^(1-1/b))=_
  rw [←ENNReal.ofReal_mul hA.le,←ENNReal.ofReal_add (mul_nonneg hA.le (mul_nonneg hc.le (Real.rpow_nonneg hm.le _))) (mul_nonneg hK.le (Real.rpow_nonneg hm.le _))]
  congr 1
  ring

theorem mainSingularWeak_output_upper {α s γ b:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1<b)(hγ:0≤γ)(hκ:actualKernelKappa α s=1/b):
    actualMixedWeakBound α s γ 0 0 1 (ENNReal.ofReal b) univ:=by
  obtain ⟨A,hA,C,hC,hK⟩:=mainSingular_kernel_majorant (γ:=γ) hα hα1 hs hs1
  obtain ⟨D,hD,hAll⟩:=mainSingularWeak_kernel_set hα hb hγ hκ hA hC
  let E:=fun x=>A*mainSingularNear α s γ x+mainSingularFar α C x
  have hEm:Measurable E:=(measurable_const.mul (mainSingularNear_measurable α s γ)).add (mainSingularFar_measurable α C)
  have hE:∀x,0≤E x:=fun x=>add_nonneg (mul_nonneg hA.le (mainSingularNear_nonneg α s γ _)) (mainSingularFar_nonneg α hC.le _)
  refine ⟨D,hD,?_⟩
  intro f U hU hUniv hU0 hUfin ell hell hL
  let m:=volume.real U
  have hm:0<m:=ENNReal.toReal_pos hU0.ne' hUfin.ne
  let a:=1-1/b
  let J:=fun x=>ENNReal.ofReal (E x)
  let G:=fun y:ℝ=>‖f y‖ₑ
  have hJ:Measurable J:=ENNReal.continuous_ofReal.measurable.comp hEm
  have hG:Measurable G:=f.continuous.measurable.eNorm
  have hF:Measurable (fun p:ℝ×ℝ=>J (p.1-p.2)*G p.2):=(hJ.comp (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd)
  have hQ:(∫⁻ x in U,actualEndpointMaximal α s γ 0 0 f x)≤ENNReal.ofReal (D*m^a)*eLpNorm f 1 volume:=by
    calc
      _≤∫⁻ x in U,∫⁻ y,J (x-y)*G y:=
        lintegral_mono (fun x=>mainSingular_maximal_convolution_bound hα hα1 hs hs1 hb.le hκ (Or.inl hb) E hE hK f x)
      _=∫⁻ y,∫⁻ x in U,J (x-y)*G y:=by rw [lintegral_lintegral_swap hF.aemeasurable]
      _≤∫⁻ y,ENNReal.ofReal (D*m^a)*G y:=by
        apply lintegral_mono
        intro y
        dsimp only
        have hmJ:Measurable (fun x:ℝ=>J (x-y)):=hJ.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hmJ]
        exact mul_le_mul_of_nonneg_right (hAll U hU hU0 hUfin y) (by positivity)
      _=_:=by rw [lintegral_const_mul _ hG,eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable]
  have hB:ENNReal.ofReal ell*volume U≤ENNReal.ofReal (D*m^a)*eLpNorm f 1 volume:=by
    have H':(∫⁻ _x:ℝ in U,ENNReal.ofReal ell)≤∫⁻ x in U,actualEndpointMaximal α s γ 0 0 f x:=lintegral_mono_ae hL
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H'
    exact H'.trans hQ
  have hmEq:volume U=ENNReal.ofReal m:=(ENNReal.ofReal_toReal hUfin.ne).symm
  have hPow:0<m^a:=Real.rpow_pos_of_pos hm _
  have hA:ENNReal.ofReal (m^a)≠0:= (ENNReal.ofReal_pos.mpr hPow).ne'
  have hExp: (1/ENNReal.ofReal b).toReal=1/b:=by rw [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofReal (zero_le_one.trans hb.le),one_div]
  rw [hExp,hmEq,ENNReal.ofReal_rpow_of_nonneg hm.le (by positivity:0≤1/b)]
  apply (ENNReal.mul_le_mul_iff_left hA ENNReal.ofReal_ne_top).mp
  have hMul:ENNReal.ofReal (m^(1/b))*ENNReal.ofReal (m^a)=ENNReal.ofReal m:=by
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _),←Real.rpow_add hm,show 1/b+a=1 by unfold a;ring,Real.rpow_one]
  rw [mul_assoc,hMul]
  calc
    _≤ENNReal.ofReal (D*m^a)*eLpNorm f 1 volume:=by rw [←hmEq];exact hB
    _=ENNReal.ofReal D*eLpNorm f 1 volume*ENNReal.ofReal (m^a):=by rw [ENNReal.ofReal_mul hD.le];ring

end
end R532
