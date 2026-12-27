module

public import R17.LayercakeStrong
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import R324.ActualPositiveDualLp

/-! ## R324.ActualTwoTailPowerIntegrals -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
lemma lintegral_rpow_zero_to {a e:ℝ}(ha:0≤ a)(he:-1<e):
    (∫⁻t in Ioo 0 a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(e+1)):=by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi:Integrable (fun t:ℝ=>t^e) (volume.restrict (Ioc 0 a)):=(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a) he).1
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioc 0 a),0≤ t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith:e+1≠0),sub_zero]
lemma lintegral_rpow_to_infty {a e:ℝ}(ha:0<a)(he:e< -1):
    (∫⁻t in Ioi a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(-(e+1))):=by
  have hi:=integrableOn_Ioi_rpow_of_lt he ha
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioi a),0≤ t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,integral_Ioi_rpow_of_lt he ha]
  congr 1
  rw [div_neg_eq_neg_div,neg_div]

lemma high_tail_point_power {u a p r:ℝ}(hu:0≤ u)(ha:0<a)(hr:0<r)(hp:r<p):
    (∫⁻t in Ioi 0,({t:ℝ|a*t<u}).indicator (fun t=>ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1))) t)=
      ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal (u^p):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|a*t<u}:=measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|a*t<u}∩Ioi 0=Ioo 0 (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
    rw [lt_div_iff₀ ha,mul_comm t a,and_comm]
  change (∫⁻t,ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1)) ∂ν.restrict {t:ℝ|a*t<u})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-r-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|a*t<u}=volume.restrict (Ioo 0 (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    lintegral_const_mul _ hm,
    lintegral_rpow_zero_to (div_nonneg hu ha.le) (by linarith:-1<p-r-1),show p-r-1+1=p-r by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  by_cases hz:u=0
  · subst u
    rw [Real.zero_rpow hr.ne',zero_mul,Real.zero_rpow (by linarith:p≠0),mul_zero]
  · have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
    rw [Real.div_rpow hu ha.le,show a^(r-p)=(a^(p-r))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
    have hMul:u^r*u^(p-r)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
    calc
      _=(u^r*u^(p-r))*((a^(p-r))⁻¹/(p-r)):=by ring
      _=_:=by rw [hMul];ring

lemma low_tail_point_power {u a p s:ℝ}(hu:0≤ u)(ha:0<a)(hp:0<p)(hs:p<s):
    (∫⁻t in Ioi 0,({t:ℝ|u≤ a*t}).indicator (fun t=>ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1))) t)=
      ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal (u^p):=by
  by_cases hz:u=0
  · subst u
    simp [Real.zero_rpow (show s≠0 by linarith),Real.zero_rpow hp.ne']
  have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|u≤ a*t}:=measurableSet_le measurable_const (measurable_const.mul measurable_id)
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|u≤ a*t}∩Ioi 0=Ici (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ici]
    rw [div_le_iff₀ ha,mul_comm t a]
    exact ⟨fun h=>h.1,fun h=>⟨h,by nlinarith⟩⟩
  change (∫⁻t,ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1)) ∂ν.restrict {t:ℝ|u≤ a*t})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-s-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|u≤ a*t}=volume.restrict (Ici (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    ←restrict_Ioi_eq_restrict_Ici,lintegral_const_mul _ hm,
    lintegral_rpow_to_infty (div_pos hu' ha) (by linarith:p-s-1< -1),show p-s-1+1=p-s by ring,
    show -(p-s)=s-p by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  rw [Real.div_rpow hu ha.le,show a^(s-p)=(a^(p-s))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
  have hMul:u^s*u^(p-s)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
  calc
    _=(u^s*u^(p-s))*((a^(p-s))⁻¹/(s-p)):=by ring
    _=_:=by rw [hMul];ring
end
end R324

end

/-! ## R324.ActualTwoTailInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
/-- Literal two-sided truncated tail interpolation. Both terms are
computed by Tonelli, including the zero-input branch at infinity.
The endpoint constants need not be uniform in auxiliary parameters. -/
theorem actual_strong_from_two_truncated_tails {F G:X→ℝ}(hmF:Measurable F)(hmG:Measurable G)
    (hF:∀x,0≤ F x)(hG:∀x,0≤ G x){r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hTail:∀t,0<t→μ {x|t<G x}≤ Cr*ENNReal.ofReal (t^(-r))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
      Cs*ENNReal.ofReal (t^(-s))*(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((G x)^p) ∂μ)≤
      (Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
        Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*(∫⁻x,ENNReal.ofReal ((F x)^p) ∂μ):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  let A:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|a*z.1<F z.2}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^r)*ENNReal.ofReal (z.1^(p-r-1))) z
  let B:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|F z.2≤ a*z.1}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^s)*ENNReal.ofReal (z.1^(p-s-1))) z
  have hmA:Measurable A:=(((hmF.comp measurable_snd).pow_const r).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-r-1)).ennreal_ofReal)).indicator
    (measurableSet_lt (measurable_const.mul measurable_fst) (hmF.comp measurable_snd))
  have hmB:Measurable B:=(((hmF.comp measurable_snd).pow_const s).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-s-1)).ennreal_ofReal)).indicator
    (measurableSet_le (hmF.comp measurable_snd) (measurable_const.mul measurable_fst))
  have hAi:∀t,(∫⁻x,A (t,x) ∂μ)=(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)*ENNReal.ofReal (t^(p-r-1)):=by
    intro t
    have he:∀x,A (t,x)=({x:X|a*t<F x}).indicator
      (fun x=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) x:=by
      intro x;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_lt measurable_const hmF),lintegral_mul_const _ (hmF.pow_const r).ennreal_ofReal]
  have hBi:∀t,(∫⁻x,B (t,x) ∂μ)=(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ)*ENNReal.ofReal (t^(p-s-1)):=by
    intro t
    have he:∀x,B (t,x)=({x:X|F x≤ a*t}).indicator
      (fun x=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) x:=by
      intro x;unfold B;by_cases hx:F x≤ a*t <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_le hmF measurable_const),lintegral_mul_const _ (hmF.pow_const s).ennreal_ofReal]
  rw [R17.power_layercake hmG hG hp]
  change (∫⁻t,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤_
  have hP:∀ᵐt∂ν,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1))≤
      Cr*ENNReal.ofReal p*(∫⁻x,A (t,x) ∂μ)+Cs*ENNReal.ofReal p*(∫⁻x,B (t,x) ∂μ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=ht
    refine (mul_le_mul_left (hTail t ht0) _).trans_eq ?_
    have he:∀e:ℝ,ENNReal.ofReal (t^(-e))*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal p*ENNReal.ofReal (t^(p-e-1)):=by
      intro e
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),←ENNReal.ofReal_mul (by linarith:0≤ p)]
      congr 1
      rw [show t^(-e)*(p*t^(p-1))=p*(t^(-e)*t^(p-1)) by ring,←Real.rpow_add ht0]
      congr 2;ring
    rw [hAi,hBi,add_mul]
    have h1:=he r
    have h2:=he s
    calc
      _=Cr*(ENNReal.ofReal (t^(-r))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
        Cs*(ENNReal.ofReal (t^(-s))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ):=by ring
      _=_:=by rw [h1,h2];ring
  refine (lintegral_mono_ae hP).trans_eq ?_
  rw [lintegral_add_left (f:=fun t=>Cr * ENNReal.ofReal p * ∫⁻x,A (t,x) ∂μ) (measurable_const.mul hmA.lintegral_prod_right') _,
    lintegral_const_mul _ hmA.lintegral_prod_right',lintegral_const_mul _ hmB.lintegral_prod_right']
  have hSwapA:(∫⁻t,∫⁻x,A (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,A (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmA.aemeasurable
  have hSwapB:(∫⁻t,∫⁻x,B (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,B (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmB.aemeasurable
  rw [hSwapA,hSwapB]
  have hA:∀x,(∫⁻t,A (t,x) ∂ν)=ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,A (t,x)=({t:ℝ|a*t<F x}).indicator
      (fun t=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) t:=by
      intro t;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    exact high_tail_point_power (hF x) ha hr hrp
  have hB:∀x,(∫⁻t,B (t,x) ∂ν)=ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,B (t,x)=({t:ℝ|F x≤ a*t}).indicator
      (fun t=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) t:=by
      intro t;unfold B;by_cases hx:F x≤ a*t <;> simp [hx]
    simp_rw [he]
    exact low_tail_point_power (hF x) ha (by linarith) hps
  simp_rw [hA,hB,lintegral_const_mul _ (hmF.pow_const p).ennreal_ofReal]
  ring
end
end R324

end

/-! ## R324.ActualSublinearInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
def BoundedData (μ:Measure X)(f:X→ℂ):Prop:=
  Measurable f ∧ Integrable f μ ∧ ∃M:ℝ,0≤ M∧∀x,‖f x‖≤ M
lemma BoundedData.indicator {f:X→ℂ}(hf:BoundedData μ f){E:Set X}(hE:MeasurableSet E):
    BoundedData μ (E.indicator f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨hm.indicator hE,hi.indicator hE,M,hM,fun x=>?_⟩
  by_cases hx:x∈E
  · simpa [Set.indicator_of_mem hx] using hB x
  · simpa [Set.indicator_of_notMem hx] using hM
lemma power_indicator_lintegral {f:X→ℂ}(hm:Measurable f){E:Set X}(hE:MeasurableSet E){r:ℝ}(hr:0<r):
    (∫⁻x,ENNReal.ofReal (‖E.indicator f x‖^r) ∂μ)=∫⁻x in E,ENNReal.ofReal (‖f x‖^r) ∂μ:=by
  rw [←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈E <;> simp [hx,Real.zero_rpow hr.ne']
lemma actual_power_markov {F:X→ℝ}(hm:Measurable F)(hF:∀x,0≤ F x){t r:ℝ}(ht:0<t)(hr:0<r):
    μ {x|t/4<F x}≤ ENNReal.ofReal (4^r)*ENNReal.ofReal (t^(-r))*(∫⁻x,ENNReal.ofReal ((F x)^r) ∂μ):=by
  have ht4:0<t/4:=by positivity
  let z:=ENNReal.ofReal ((t/4)^r)
  have hz:z≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht4 _))
  have hzt:z≠⊤:=ENNReal.ofReal_ne_top
  have hM:=meas_ge_le_lintegral_div (μ:=μ) ((hm.pow_const r).ennreal_ofReal.aemeasurable) hz hzt
  refine (measure_mono (show {x|t/4<F x}⊆{x|z≤ ENNReal.ofReal (F x^r)} from ?_)).trans (hM.trans_eq ?_)
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht4.le (le_of_lt hx) hr.le)
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  unfold z
  rw [←ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht4 _),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [Real.div_rpow ht.le (by norm_num:0≤(4:ℝ)),Real.rpow_neg ht.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht r),ne_of_gt (Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) r)]
/-- Actual sublinear interpolation on bounded integrable data. The coarse
    factor 2 allows operators built from finite Euclidean square sums. -/
theorem actual_sublinear_interpolation (T:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤ T f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(T f x+T g x))
    {r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^r) ∂μ)≤ Cr*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^s) ∂μ)≤ Cs*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  refine actual_strong_from_two_truncated_tails hf.1.norm (hm _ hf) (fun x=>norm_nonneg _) (hpos _ hf)
     hr hrp hps hp ha _ _ ?_
  intro t ht
  let E: Set X:={x|a*t<‖f x‖}
  have hmE:MeasurableSet E:=measurableSet_lt measurable_const hf.1.norm
  let L:=E.indicator f
  let S:=Eᶜ.indicator f
  have hL:=hf.indicator hmE
  have hS':=hf.indicator hmE.compl
  have he:f=L+S:=by
    funext x
    change f x=E.indicator f x+Eᶜ.indicator f x
    by_cases hx:x∈E <;> simp [hx]
  have hh:{x|t<T f x}⊆{x|t/4<T L x}∪{x|t/4<T S x}:=by
    intro x hx
    by_contra hn
    have h1:¬t/4<T L x:=fun h=>hn (Or.inl h)
    have h2:¬t/4<T S x:=fun h=>hn (Or.inr h)
    have h3:=hSub L S hL hS' x
    rw [←he] at h3
    change t<T f x at hx
    linarith
  refine (measure_mono hh).trans ((measure_union_le _ _).trans ?_)
  have hhL:= (actual_power_markov (hm _ hL) (hpos _ hL) (r:=r) ht hr).trans
    (mul_le_mul_right (hR _ hL) _)
  have hhS:= (actual_power_markov (hm _ hS') (hpos _ hS') (r:=s) ht (by linarith)).trans
    (mul_le_mul_right (hS _ hS') _)
  unfold L at hhL
  unfold S at hhS
  rw [power_indicator_lintegral hf.1 hmE hr] at hhL
  rw [power_indicator_lintegral hf.1 hmE.compl (by linarith:0<s)] at hhS
  have hE':Eᶜ={x|‖f x‖≤ a*t}:=by ext x; simp [E,not_lt]
  rw [hE'] at hhS
  unfold L S
  rw [hE']
  refine (add_le_add hhL hhS).trans_eq ?_
  unfold E
  ring
end
end R324

end

/-! ## R324.ActualComplexDualLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def complexNormPhase (z:ℂ):ℂ:=if z=0 then 0 else z/(‖z‖:ℂ)
lemma complexNormPhase_measurable:Measurable complexNormPhase:=by
  unfold complexNormPhase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))
lemma complexNormPhase_norm_le (z:ℂ):‖complexNormPhase z‖≤1:=by
  unfold complexNormPhase
  split_ifs with h
  · norm_num
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
lemma complexNormPhase_pair (z:ℂ):z*conj (complexNormPhase z)=(‖z‖:ℂ):=by
  unfold complexNormPhase
  split_ifs with h
  · simp [h]
  · rw [map_div₀,Complex.conj_ofReal,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    have hN:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp <;> ring
lemma complexNorming_pair (z:ℂ){h:ℝ}(hh:0≤ h):
    z*conj (complexNormPhase z*(h:ℂ))=(‖z‖*h:ℝ):=by
  rw [map_mul,Complex.conj_ofReal,←mul_assoc,complexNormPhase_pair,Complex.ofReal_mul]

theorem actual_complex_scalar_dual {F:Plane→ℂ}(hmF:Measurable F){M:ℝ}(hMF:∀x,‖F x‖≤ M)
    {p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:Plane→ℂ,BoundedData volume g→ENNReal.ofReal ‖∫x,F x*conj (g x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖g x‖^(p/(p-1))))^(1/(p/(p-1)))):
    (∫⁻x,ENNReal.ofReal (‖F x‖^p))≤ D^p:=by
  have hM:0≤ M:=(norm_nonneg (F 0)).trans (hMF 0)
  have h:=actual_positive_dual_moment (F:=fun x=>ENNReal.ofReal ‖F x‖) hmF.norm.ennreal_ofReal
    (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x=>ENNReal.ofReal_le_ofReal (hMF x)) hp D
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤ p)]
  apply h
  intro u hmu hiu hu hBu
  let s:=p/(p-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩:=hBu
  have hN0:0≤ N:=(hu 0).trans (hN 0)
  let g:Plane→ℂ:=fun x=>complexNormPhase (F x)*(u x:ℂ)
  have hmg:Measurable g:=(complexNormPhase_measurable.comp hmF).mul (Complex.continuous_ofReal.measurable.comp hmu)
  have hgB:∀x,‖g x‖≤ u x:=by
    intro x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu x)]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) (hu x)).trans_eq (one_mul _)
  have hig:Integrable g:=hiu.mono' hmg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hG:=hTest g ⟨hmg,hig,N,hN0,fun x=>(hgB x).trans (hN x)⟩
  have hEq:∀x,F x*conj (g x)=(‖F x‖*u x:ℝ):=fun x=>complexNorming_pair _ (hu x)
  have hI:Integrable (fun x=>‖F x‖*u x):=by
    apply (hiu.const_mul M).mono' (hmF.norm.mul hmu).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      change ‖‖F x‖*u x‖ ≤ M*u x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu x))]
      exact mul_le_mul_of_nonneg_right (hMF x) (hu x)
  simp_rw [hEq] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>mul_nonneg (norm_nonneg _) (hu x)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>mul_nonneg (norm_nonneg _) (hu x))] at hG
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hG
  refine hG.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hgB x) hs.le))) (by positivity:0≤1/s)) _)
end
end R324

end
