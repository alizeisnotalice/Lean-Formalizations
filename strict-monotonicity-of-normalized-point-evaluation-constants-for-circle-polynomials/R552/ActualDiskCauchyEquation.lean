module
public import R552.ActualDiskCauchyDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def diskHReverse (t w:ℂ):ℂ:=t/(w-t)
def diskKReverse (α:Multiset ℂ)(p r:ℝ)(w:ℂ):ℂ:=
  -((p/2:ℝ):ℂ)*(α.map fun t=>diskHReverse t w).sum+
    ((1+(α.card:ℝ)*p/2:ℝ):ℂ)*diskHReverse (r:ℂ) w

theorem diskHReverse_boundary {t w:ℂ}(ht:‖t‖<1)(hw:‖w‖=1):
    diskHReverse t w=conj (diskH t w):=by
  have hU:w*conj w=1:=by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,hw];norm_num
  have hne:w-t≠0:=by intro h;rw[sub_eq_zero.mp h] at hw;linarith
  unfold diskHReverse diskH
  simp only [map_div₀,map_mul,map_sub,map_one,starRingEnd_apply,star_star]
  change t/(w-t)=t*conj w/(1-t*conj w)
  have he:1-t*conj w=(w-t)*conj w:=by rw[sub_mul,hU]
  rw[he]
  have hC:conj w≠0:=by rw[←norm_ne_zero_iff,Complex.norm_conj,hw];norm_num
  field_simp [hne,hC]

theorem diskKReverse_boundary {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){w:ℂ}(hw:‖w‖=1):
    diskKReverse α p r w=conj (diskK α p r w):=by
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hsum:(α.map fun t=>diskHReverse t w).sum=conj ((α.map fun t=>diskH t w).sum):=by
    induction α using Multiset.induction_on with
    | empty=>simp
    | cons t α ih=>
      rw[Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,map_add,diskHReverse_boundary (hα t (Multiset.mem_cons_self _ _)) hw,
        ih (fun u hu=>hα u (Multiset.mem_cons_of_mem hu))]
  rw[diskK_factor_formula,diskKReverse,hsum,diskHReverse_boundary hr hw]
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal]

lemma circle_multiset_mul_integral (c:CirclePoint→ℂ)(hc:Continuous c)(α:Multiset ℂ)
    (g:ℂ→CirclePoint→ℂ)(hg:∀t∈α,Continuous (g t)):
    (∫x:CirclePoint,c x*(α.map fun t=>g t x).sum∂circleProbability)=
      (α.map fun t=>∫x:CirclePoint,c x*g t x∂circleProbability).sum:=by
  have hCont(β:Multiset ℂ)(hβ:∀t∈β,Continuous (g t)):Continuous (fun x:CirclePoint=>(β.map fun t=>g t x).sum):=by
    induction β using Multiset.induction_on with
    | empty=>simpa using (continuous_const:Continuous (fun _:CirclePoint=>(0:ℂ)))
    | cons t β ih=>simp only[Multiset.map_cons,Multiset.sum_cons];exact (hβ t (Multiset.mem_cons_self _ _)).add (ih (fun u hu=>hβ u (Multiset.mem_cons_of_mem hu)))
  induction α using Multiset.induction_on with
  | empty=>simp
  | cons t α ih=>
    have ht:=hg t (Multiset.mem_cons_self _ _)
    have htail:∀u∈α,Continuous (g u):=fun u hu=>hg u (Multiset.mem_cons_of_mem hu)
    have hI:Integrable (fun x:CirclePoint=>c x*g t x) circleProbability:=
      (hc.mul ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hJ:Integrable (fun x:CirclePoint=>c x*(α.map fun u=>g u x).sum) circleProbability:=
      (hc.mul (hCont α htail)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw[Multiset.map_cons,Multiset.sum_cons,mul_add,integral_add hI hJ,ih htail]

theorem actual_disk_k_projection {α:Multiset ℂ}{p r:ℝ}{m:CirclePoint→ℝ}(hm:Continuous m)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(m x:ℂ)∂circleProbability)=1)
    {M:ℂ→ℂ}(hM:∀w:ℂ,‖w‖<1→M w=weightedCauchy m w)
    (hMt:∀t∈α,M t=1){w:ℂ}(hw:‖w‖<1){δ:ℝ}(hδ:M (r:ℂ)-1=(δ:ℂ)):
    (∫x:CirclePoint,(m x:ℂ)*diskK α p r (circleCoord x)*diskKernel w (circleCoord x)∂circleProbability)=
      diskK α p r w*M w+((1+(α.card:ℝ)*p/2:ℝ):ℂ)*(1+diskH (r:ℂ) w)*(δ:ℂ):=by
  let c(x:CirclePoint):ℂ:=(m x:ℂ)*diskKernel w (circleCoord x)
  let b:ℝ:=1+(α.card:ℝ)*p/2
  have hc:Continuous c:=(Complex.continuous_ofReal.comp hm).mul (diskKernel_continuous_circle hw)
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hI(t:ℂ)(ht:‖t‖<1):
      (∫x:CirclePoint,c x*diskH t (circleCoord x)∂circleProbability)=diskH t w*M w+(1+diskH t w)*conj (M t-1):=by
    rw[hM w hw,hM t ht,←weightedCauchy_h_product hm ht hw hMass]
    apply integral_congr_ae;filter_upwards with x;unfold c;ring
  have hS:(∫x:CirclePoint,c x*(α.map fun t=>diskH t (circleCoord x)).sum∂circleProbability)=
      (α.map fun t=>diskH t w).sum*M w:=by
    rw[circle_multiset_mul_integral c hc α _ (fun t ht=>diskH_continuous_circle (hα t ht))]
    have he(t:ℂ)(ht:t∈α):(∫x:CirclePoint,c x*diskH t (circleCoord x)∂circleProbability)=diskH t w*M w:=by
      rw[hI t (hα t ht),hMt t ht,sub_self,map_zero,mul_zero,add_zero]
    rw[Multiset.map_congr rfl he]
    rw[Multiset.sum_map_mul_right]
  have hSInt:Integrable (fun x:CirclePoint=>c x*(α.map fun t=>diskH t (circleCoord x)).sum) circleProbability:=
    (hc.mul (diskH_multiset_continuous_circle hα)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRInt:Integrable (fun x:CirclePoint=>c x*diskH (r:ℂ) (circleCoord x)) circleProbability:=
    (hc.mul (diskH_continuous_circle hr)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _=∫x:CirclePoint,-((p/2:ℝ):ℂ)*(c x*(α.map fun t=>diskH t (circleCoord x)).sum)+(b:ℂ)*(c x*diskH (r:ℂ) (circleCoord x))∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      rw[diskK_factor_formula]
      dsimp[b,c]
      ring
    _=_:=by rw[integral_add (hSInt.const_mul _) (hRInt.const_mul _),integral_const_mul,integral_const_mul,hS,hI _ hr,hδ,Complex.conj_ofReal,diskK_factor_formula];dsimp[b];ring

theorem actual_disk_conj_k_projection {α:Multiset ℂ}{p r:ℝ}{m:CirclePoint→ℝ}(hm:Continuous m)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    {M:ℂ→ℂ}(hM:∀w:ℂ,‖w‖<1→M w=weightedCauchy m w)
    (hMt:∀t∈α,M t=1){w:ℂ}(hw:‖w‖<1)(hwt:∀t∈α,w≠t)(hwr:w≠(r:ℂ))
    {δ:ℝ}(hδ:M (r:ℂ)-1=(δ:ℂ)):
    (∫x:CirclePoint,(m x:ℂ)*conj (diskK α p r (circleCoord x))*diskKernel w (circleCoord x)∂circleProbability)=
      diskKReverse α p r w*(M w-1)-((1+(α.card:ℝ)*p/2:ℝ):ℂ)*diskHReverse (r:ℂ) w*(δ:ℂ):=by
  let c(x:CirclePoint):ℂ:=(m x:ℂ)*diskKernel w (circleCoord x)
  let b:ℝ:=1+(α.card:ℝ)*p/2
  have hc:Continuous c:=(Complex.continuous_ofReal.comp hm).mul (diskKernel_continuous_circle hw)
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hI(t:ℂ)(ht:‖t‖<1)(hwt:w≠t):
      (∫x:CirclePoint,c x*conj (diskH t (circleCoord x))∂circleProbability)=diskHReverse t w*(M w-M t):=by
    rw[hM w hw,hM t ht,diskHReverse,←weightedCauchy_conj_h_product hm ht hw hwt]
    apply integral_congr_ae;filter_upwards with x;unfold c;ring
  have hC:∀t∈α,Continuous (fun x:CirclePoint=>conj (diskH t (circleCoord x))):=fun t ht=>Complex.continuous_conj.comp (diskH_continuous_circle (hα t ht))
  have hSumConj (z:ℂ):(α.map fun t=>conj (diskH t z)).sum=conj ((α.map fun t=>diskH t z).sum):=by
    rw[map_multiset_sum,Multiset.map_map]
    rfl
  have hS:(∫x:CirclePoint,c x*(α.map fun t=>conj (diskH t (circleCoord x))).sum∂circleProbability)=
      (α.map fun t=>diskHReverse t w).sum*(M w-1):=by
    rw[circle_multiset_mul_integral c hc α _ hC]
    have he(t:ℂ)(ht:t∈α):(∫x:CirclePoint,c x*conj (diskH t (circleCoord x))∂circleProbability)=diskHReverse t w*(M w-1):=by
      rw[hI t (hα t ht) (hwt t ht),hMt t ht]
    rw[Multiset.map_congr rfl he]
    rw[Multiset.sum_map_mul_right]
  have hSInt:Integrable (fun x:CirclePoint=>c x*(α.map fun t=>conj (diskH t (circleCoord x))).sum) circleProbability:=by
    simp_rw[hSumConj]
    exact (hc.mul (Complex.continuous_conj.comp (diskH_multiset_continuous_circle hα))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRInt:Integrable (fun x:CirclePoint=>c x*conj (diskH (r:ℂ) (circleCoord x))) circleProbability:=
    (hc.mul (Complex.continuous_conj.comp (diskH_continuous_circle hr))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd:M (r:ℂ)=1+(δ:ℂ):=by linear_combination hδ
  calc
    _=∫x:CirclePoint,-((p/2:ℝ):ℂ)*(c x*(α.map fun t=>conj (diskH t (circleCoord x))).sum)+(b:ℂ)*(c x*conj (diskH (r:ℂ) (circleCoord x)))∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      rw[diskK_factor_formula,hSumConj]
      simp only [map_add,map_mul,map_neg,Complex.conj_ofReal]
      dsimp[b,c]
      ring
    _=_:=by rw[integral_add (hSInt.const_mul _) (hRInt.const_mul _),integral_const_mul,integral_const_mul,hS,hI _ hr hwr,hd,diskKReverse];dsimp[b];ring
end R552
