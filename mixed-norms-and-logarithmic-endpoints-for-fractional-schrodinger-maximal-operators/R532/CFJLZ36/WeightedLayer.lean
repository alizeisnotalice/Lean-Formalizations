module
public import R532.CFJLZ36.HardyTail

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact weighted layer-cake identity, valid for powers strictly greater than zero. -/
theorem layerWeighted {b:ℝ→ℝ}{w:ℝ→ℝ≥0∞}(hb:Measurable b)(hbn:∀x,0≤b x)
    (hw:Measurable w){p:ℝ}(hp:0<p):
    (∫⁻l in Ioi (0:ℝ),ENNReal.ofReal (l^(p-1))*(∫⁻x in {x|l<b x},w x)) =
      ENNReal.ofReal (1/p)*(∫⁻x,w x*ENNReal.ofReal (b x^p)):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let A:=fun z:ℝ×ℝ=>({z:ℝ×ℝ|z.1<b z.2}).indicator
      (fun z=>ENNReal.ofReal (z.1^(p-1))*w z.2) z
  have hm:Measurable A:=((measurable_fst.pow_const (p-1)).ennreal_ofReal.mul
    (hw.comp measurable_snd)).indicator (measurableSet_lt measurable_fst (hb.comp measurable_snd))
  have hL (l:ℝ):(∫⁻x,A (l,x))=ENNReal.ofReal (l^(p-1))*(∫⁻x in {x|l<b x},w x):=by
    have hS:MeasurableSet {x|l<b x}:=measurableSet_lt measurable_const hb
    have he:(fun x=>A (l,x))=fun x=>ENNReal.ofReal (l^(p-1))*({x|l<b x}:Set ℝ).indicator w x:=by
      funext x
      by_cases hx:l<b x <;> simp [A,hx]
    rw [he,lintegral_const_mul _ (hw.indicator hS),lintegral_indicator hS]
  have hR (x:ℝ):(∫⁻l,A (l,x)∂μ)=ENNReal.ofReal (1/p)*(w x*ENNReal.ofReal (b x^p)):=by
    have he:(fun l=>A (l,x))=fun l=>(Iio (b x)).indicator (fun l=>ENNReal.ofReal (l^(p-1))) l*w x:=by
      funext l
      by_cases hl:l<b x <;> simp [A,hl]
    have hh:Measurable (fun l:ℝ=>ENNReal.ofReal (l^(p-1))):=(measurable_id.pow_const _).ennreal_ofReal
    rw [he,lintegral_mul_const _ (hh.indicator measurableSet_Iio),lintegral_indicator measurableSet_Iio]
    have hM:μ.restrict (Iio (b x))=volume.restrict (Ioo 0 (b x)):=by
      unfold μ;rw [Measure.restrict_restrict measurableSet_Iio];congr 1;ext l;simp [and_comm]
    rw [hM,restrict_Ioo_eq_restrict_Ioc]
    have H:=R17.truncated_power_integral (p:=p+1) (by linarith) (hbn x)
    rw [show p+1-2=p-1 by ring,show p+1-1=p by ring] at H
    rw [H,div_eq_mul_inv,mul_comm (b x^p),ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),one_div]
    ac_rfl
  calc
    _ = ∫⁻l,∫⁻x,A (l,x)∂volume∂μ:=lintegral_congr (fun l=>(hL l).symm)
    _ = ∫⁻x,∫⁻l,A (l,x)∂μ∂volume:=lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻x,ENNReal.ofReal (1/p)*(w x*ENNReal.ofReal (b x^p)):=lintegral_congr hR
    _ = _:=by
      have hh:Measurable (fun x=>w x*ENNReal.ofReal (b x^p)):=hw.mul ((hb.pow_const _).ennreal_ofReal)
      rw [lintegral_const_mul _ hh]

def tailDistribution (g:ℝ→ℝ)(u:ℝ):ℝ≥0∞:=(volume {x|u<g x})^(1/2:ℝ)

def lorentzLayer (g:ℝ→ℝ):ℝ≥0∞:=lorentzTail (tailDistribution g) 0

theorem tailDistribution_measurable (g:ℝ→ℝ):Measurable (tailDistribution g):=by
  apply Antitone.measurable
  intro a b hab
  exact ENNReal.rpow_le_rpow (measure_mono (fun x (hx:b<g x)=>hab.trans_lt hx)) (by norm_num)

theorem tailDistribution_weighted {g:ℝ→ℝ}(hg:Measurable g)(hgn:∀x,0≤g x)
    {q:ℝ}(hq:2<q):
    (∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (u^(q-1))*(tailDistribution g u)^2)=
      ENNReal.ofReal (1/q)*(∫⁻x,ENNReal.ofReal (g x^q)):=by
  have HH:=layerWeighted hg hgn (measurable_const : Measurable (fun _ :ℝ => (1:ℝ≥0∞))) (by linarith:0<q)
  simp only [lintegral_const,MeasurableSet.univ,Measure.restrict_apply,univ_inter,one_mul] at HH
  have hE (u:ℝ):(tailDistribution g u)^2=volume {x|u<g x}:=by
    unfold tailDistribution
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]
  simpa only [hE] using HH

end
end R532.CFJLZ36
