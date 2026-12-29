module
public import R532.Gliding.MainSingularStrictFinal
public import R532.ShortInteriorHLSMax
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def lorentzTail (F:ℝ→ℝ≥0∞)(l:ℝ):ℝ≥0∞:=∫⁻u in Ioi l,F u

theorem tailPower_exact {v l:ℝ}(hv:1<v)(hl:0<l):
    (∫⁻u in Ioi l,ENNReal.ofReal (u^(-v)))=ENNReal.ofReal (l^(1-v)/(v-1)):=by
  have hI:=integrableOn_Ioi_rpow_of_lt (show -v< -1 by linarith) hl
  have hN:∀ᵐu∂volume.restrict (Ioi l),0≤u^(-v):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (hl.trans hu).le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI hN,integral_Ioi_rpow_of_lt (by linarith : -v< -1) hl]
  congr 1
  rw [show -v+1=1-v by ring]
  field_simp [show 1-v≠0 by linarith,show v-1≠0 by linarith]
  <;> ring

theorem tailCauchy {F:ℝ→ℝ≥0∞}(hF:Measurable F){v l:ℝ}(hv:1<v)(hl:0<l):
    lorentzTail F l ^(2:ℝ)≤ENNReal.ofReal (l^(1-v)/(v-1))*
      (∫⁻u in Ioi l,ENNReal.ofReal (u^v)*(F u)^2):=by
  let μ:=volume.restrict (Ioi l)
  let A:=fun u:ℝ=>ENNReal.ofReal (u^(-v/2))
  let B:=fun u:ℝ=>ENNReal.ofReal (u^(v/2))*F u
  have hA:Measurable A:=(measurable_id.pow_const _).ennreal_ofReal
  have hB:Measurable B:=(measurable_id.pow_const _).ennreal_ofReal.mul hF
  have hAB:∀ᵐu∂μ,A u*B u=F u:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hu0:=hl.trans hu
    unfold A B
    rw [←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _),←Real.rpow_add hu0,
      show -v/2+v/2=0 by ring,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
  have hA2:(∫⁻u,A u^(2:ℝ) ∂μ)=ENNReal.ofReal (l^(1-v)/(v-1)):=by
    refine (lintegral_congr_ae ?_).trans (tailPower_exact hv hl)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    unfold A
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hl.trans hu).le _) (by norm_num),←Real.rpow_mul (hl.trans hu).le,show -v/2*2= -v by ring]
  have hB2:(∫⁻u,B u^(2:ℝ) ∂μ)=(∫⁻u in Ioi l,ENNReal.ofReal (u^v)*(F u)^2):=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    unfold B
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hl.trans hu).le _) (by norm_num),←Real.rpow_mul (hl.trans hu).le,show v/2*2=v by ring ]
    rw [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  have hConj:Real.HolderConjugate 2 2:=by rw [Real.holderConjugate_iff];norm_num
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj (f:=A) (g:=B) hA.aemeasurable hB.aemeasurable
  have HH:=ENNReal.rpow_le_rpow H (show (0:ℝ)≤2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,←ENNReal.rpow_mul,show 1/(2:ℝ)*2=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one,hA2,hB2] at HH
  have H':(∫⁻u,A u*B u∂μ)=lorentzTail F l:=lintegral_congr_ae hAB
  -- The Holder theorem writes its pointwise product using Pi.mul.
  change ((∫⁻u,A u*B u∂μ)^(2:ℝ))≤_ at HH
  rw [H'] at HH
  exact HH

/-- The exact tail estimate used in CFJLZ (3.17), proved by weighted
Cauchy–Schwarz and Tonelli rather than assuming Hardy's inequality. -/
theorem weightedHardyTail {F:ℝ→ℝ≥0∞}(hF:Measurable F){q:ℝ}(hq:2<q):
    ∃C>0,(∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(q-3))*(lorentzTail F l)^(2:ℝ))≤
      ENNReal.ofReal C*(∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (u^(q-1))*(F u)^2):=by
  let v:=q/2
  have hv:1<v:=by unfold v;linarith
  have hv':0<q-1-v:=by unfold v;linarith
  let C:=1/((v-1)*(q-1-v))
  have hC:0<C:=by unfold C;positivity [sub_pos.mpr hv]
  refine ⟨C,hC,?_⟩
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
