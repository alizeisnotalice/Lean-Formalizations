module
public import R532.CFJLZ36.HardyTail

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem weightedHardyTail_uniform {F:ℝ→ℝ≥0∞}(hF:Measurable F){q:ℝ}(hq:2<q):
    (∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(q-3))*(lorentzTail F l)^(2:ℝ))≤
      ENNReal.ofReal (1/((q/2-1)*(q-1-q/2)))*(∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (u^(q-1))*(F u)^2):=by
  let v:=q/2
  have hv:1<v:=by unfold v;linarith
  have hv':0<q-1-v:=by unfold v;linarith
  let C:=1/((v-1)*(q-1-v))
  have hC:0<C:=by unfold C;positivity [sub_pos.mpr hv]
  change _≤ENNReal.ofReal C*_
  let μ:=volume.restrict (Ioi (0:ℝ))
  let A:=fun p:ℝ×ℝ=>({p:ℝ×ℝ|p.1<p.2}).indicator
      (fun p=>ENNReal.ofReal (p.1^(q-2-v))*ENNReal.ofReal (p.2^v)*(F p.2)^2) p
  have hG:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.1^(q-2-v))*ENNReal.ofReal (p.2^v)*(F p.2)^2):=
    ((measurable_fst.pow_const _).ennreal_ofReal.mul (measurable_snd.pow_const v).ennreal_ofReal).mul ((hF.comp measurable_snd).pow_const (2:ℕ))
  have hA:Measurable A:=hG.indicator (measurableSet_lt measurable_fst measurable_snd)

  have hComp:(∫⁻l,ENNReal.ofReal (l^(q-3))*(lorentzTail F l)^(2:ℝ) ∂μ)≤
      ∫⁻l,ENNReal.ofReal (1/(v-1))*(∫⁻u,A (l,u)∂μ)∂μ:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with l hl
    have hl0:0<l:=hl
    have H:=tailCauchy hF hv hl0
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    have hI:(∫⁻u,A (l,u)∂μ)=ENNReal.ofReal (l^(q-2-v))*(∫⁻u in Ioi l,ENNReal.ofReal (u^v)*(F u)^2):=by
      have HE:(fun u=>A (l,u))=fun u=>ENNReal.ofReal (l^(q-2-v))*(Ioi l).indicator (fun u=>ENNReal.ofReal (u^v)*(F u)^2) u:=by
        funext u
        by_cases h:l<u
        · simp [A,h,mul_assoc]
        · simp [A,h]
      have hm : Measurable (fun u : ℝ => ENNReal.ofReal (u^v)*(F u)^2) :=
        ((measurable_id.pow_const v).ennreal_ofReal.mul (hF.pow_const (2:ℕ)))
      rw [HE,lintegral_const_mul _ (hm.indicator measurableSet_Ioi),lintegral_indicator measurableSet_Ioi]
      have hM:μ.restrict (Ioi l)=volume.restrict (Ioi l):=by unfold μ;rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt hl0))]
      rw [hM]
    rw [hI,←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg hl0.le _),div_eq_mul_inv,←mul_assoc,
      ←Real.rpow_add hl0,show q-3+(1-v)=q-2-v by ring]
    rw [mul_comm (l^(q-2-v)) _,ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),one_div,mul_assoc]
  refine hComp.trans_eq ?_
  have hInner:Measurable (fun l=>∫⁻u,A (l,u)∂μ):=hA.lintegral_prod_right
  rw [lintegral_const_mul _ hInner,lintegral_lintegral_swap hA.aemeasurable]
  have hEq (u:ℝ)(hu:0<u):(∫⁻l,A (l,u)∂μ)=
      ENNReal.ofReal (1/(q-1-v))*(ENNReal.ofReal (u^(q-1))*(F u)^2):=by
    have HE:(fun l=>A (l,u))=fun l=>(Iio u).indicator (fun l=>ENNReal.ofReal (l^(q-2-v))) l*(ENNReal.ofReal (u^v)*(F u)^2):=by
      funext l
      by_cases h:l<u
      · simp [A,h,mul_assoc]
      · simp [A,h]
    have hm : Measurable (fun l:ℝ => ENNReal.ofReal (l^(q-2-v))) := (measurable_id.pow_const _).ennreal_ofReal
    rw [HE,lintegral_mul_const _ (hm.indicator measurableSet_Iio),lintegral_indicator measurableSet_Iio]
    have hM:μ.restrict (Iio u)=volume.restrict (Ioo 0 u):=by unfold μ;rw [Measure.restrict_restrict measurableSet_Iio];congr 1;ext l;simp [and_comm]
    rw [hM,restrict_Ioo_eq_restrict_Ioc]
    have H:=R17.truncated_power_integral (p:=q-v) (by linarith) hu.le
    rw [show q-v-2=q-2-v by ring,show q-v-1=q-1-v by ring] at H
    rw [H]
    rw [div_eq_mul_inv,mul_comm (u^(q-1-v)),ENNReal.ofReal_mul (inv_nonneg.mpr hv'.le),one_div]
    rw [←mul_assoc,←mul_assoc (ENNReal.ofReal ((q-1-v)⁻¹)),mul_assoc (ENNReal.ofReal ((q-1-v)⁻¹)),←ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),←Real.rpow_add hu,
      show q-1-v+v=q-1 by ring,mul_assoc]
  have hJ:(∫⁻u,∫⁻l,A (l,u)∂μ ∂μ)=
      ∫⁻u,ENNReal.ofReal (1/(q-1-v))*(ENNReal.ofReal (u^(q-1))*(F u)^2)∂μ:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact hEq u hu
  have hm : Measurable (fun u:ℝ=>ENNReal.ofReal (u^(q-1))*(F u)^2) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul (hF.pow_const (2:ℕ))
  rw [hJ,lintegral_const_mul _ hm,←mul_assoc,
    ←ENNReal.ofReal_mul (one_div_nonneg.mpr (by linarith))]
  congr 2
  unfold C
  field_simp [show v-1≠0 by linarith,hv'.ne']

end
end R532.CFJLZ36
