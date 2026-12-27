module

public import R324.ActualComplexDualLp
public import R324.ActualAdaptiveBregmanLp
public import R324.ActualAngularJumpCost
public import R324.ActualAngularAtomCosts

/-! ## R324.ActualPositiveAnnulusVectorAllP -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_cauchy (f g:I→Plane→ℝ≥0∞)(x:Plane):
    (∑i,f i x*g i x)≤(vectorPosSq f x)^(1/2:ℝ)*(vectorPosSq g x)^(1/2:ℝ):=by
  letI:MeasurableSpace I:=⊤
  letI:MeasurableSingletonClass I:=⟨fun _=>by trivial⟩
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count:Measure I) Real.HolderConjugate.two_two
    (f:=fun i=>f i x) (g:=fun i=>g i x) (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply,lintegral_count,tsum_fintype] at h
  simpa only [vectorPosSq,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h

def positiveAnnulusAdjoint (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x+annulusShift R p) ∂annularAbsMeasure K
lemma positiveAnnulusAdjoint_reflect (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):
    positiveAnnulusAdjoint K R F x=positiveAnnulus K R (fun y=>F (-y)) (-x):=by
  unfold positiveAnnulusAdjoint positiveAnnulus
  simp_rw [neg_sub,sub_neg_eq_add,add_comm]
lemma positiveAnnulusAdjoint_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulusAdjoint K R F):=by
  rw [show positiveAnnulusAdjoint K R F=(fun x=>positiveAnnulus K R (fun y=>F (-y)) (-x)) from funext (positiveAnnulusAdjoint_reflect K R F)]
  exact (positiveAnnulus_measurable hmK hK R (hF.comp continuous_neg.measurable)).comp continuous_neg.measurable

theorem actual_positive_annular_adjoint_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let g:=fun i (x:Plane)=>f i (-x)
  let T:=fun i=>positiveAnnulus K (r i) (g i)
  have hg:∀i,Measurable (g i):=fun i=>(hf i).comp continuous_neg.measurable
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hg i)
  have hh:=actual_positive_annular_vector_above_two hmK hK r hr g hg (fun i x=>hM i (-x)) hM0 hq
  have hneg:MeasurePreserving (fun x:Plane=>-x) volume volume:=Measure.measurePreserving_neg _
  have he:∀x,vectorPosSq (fun i=>positiveAnnulusAdjoint K (r i) (f i)) x=vectorPosSq T (-x):=by
    intro x;unfold vectorPosSq T g;simp_rw [positiveAnnulusAdjoint_reflect]
  rw [show (∫⁻x,(vectorPosSq g x)^q)=(∫⁻x,(vectorPosSq f x)^q) from
    hneg.lintegral_comp ((vectorPosSq_measurable hf).pow_const q)] at hh
  simp_rw [he]
  rw [hneg.lintegral_comp ((vectorPosSq_measurable ht).pow_const q)]
  exact hh

theorem actual_positive_annular_vector_below_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hp:1<p)(hp2:p<2):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      (vectorAnnularHighC K (p/(p-1)/2))^(p/2)*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let s:=p/(p-1)
  let C:=vectorAnnularHighC K (s/2)
  let D:=C^(1/2:ℝ)*(∫⁻x,(vectorPosSq f x)^(p/2))^(1/p)
  have hs:1<s/2:=by
    unfold s
    rw [div_div]
    apply (lt_div_iff₀ (mul_pos (by linarith:0<p-1) (by norm_num:0<(2:ℝ)))).2
    linarith
  have hs0:0<s:=by linarith
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hTb:∀i x,T i x≤ angularMass K*M:=fun i x=>positiveAnnulus_bound hmK hK _ (hM i) x
  have hTbt:angularMass K*M≠⊤:=ENNReal.mul_ne_top (angularMass_ne_top hK) hM0
  have hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∫⁻x,∑i,T i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s):=by
    intro g hg hgB
    obtain ⟨A,hAt,hB⟩:=hgB
    let B:=fun i=>positiveAnnulusAdjoint K (r i) (g i)
    have hmB:∀i,Measurable (B i):=fun i=>positiveAnnulusAdjoint_measurable hmK hK _ (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*B i x:=by
      rw [lintegral_finsetSum (f:=fun i x=>T i x*g i x) _ (fun i _=>(ht i).mul (hg i)),lintegral_finsetSum (f:=fun i x=>f i x*B i x) _ (fun i _=>(hf i).mul (hmB i))]
      apply Finset.sum_congr rfl
      intro i hi
      exact actual_positiveAnnulus_pair_ennreal hmK hK _ (hf i) (hg i)
    rw [hSwap]
    refine (lintegral_mono (vectorPosSq_cauchy f B)).trans ?_
    let F:=fun x=>(vectorPosSq f x)^(1/2:ℝ)
    let G:=fun x=>(vectorPosSq B x)^(1/2:ℝ)
    have hmF:Measurable F:=(vectorPosSq_measurable hf).pow_const _
    have hmG:Measurable G:=(vectorPosSq_measurable hmB).pow_const _
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmF.aemeasurable hmG.aemeasurable
    change (∫⁻x,F x*G x)≤(∫⁻x,(F x)^p)^(1/p)*(∫⁻x,(G x)^s)^(1/s) at hh
    unfold F G at hh
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,show (1/2:ℝ)*s=s/2 by ring] at hh
    have hA:=actual_positive_annular_adjoint_above_two hmK hK r hr g hg hB hAt hs
    have hA':(∫⁻x,(vectorPosSq B x)^(s/2))^(1/s)≤(C^(s/2)*(∫⁻x,(vectorPosSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (hh.trans (mul_le_mul_right hA' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show (s/2)*(1/s)=1/2 by field_simp <;> ring]
    unfold D
    ring
  have h:=actual_positive_vector_dual ht hTbt hTb hp D hTest
  refine h.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (1/2:ℝ)*p=p/2 by ring,one_div_mul_cancel (by linarith:p≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualAnnularVectorAllP -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {I:Type*}[Fintype I]
lemma actualAnnulusAt_norm_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤ positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_left
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  exact hN
lemma actual_positiveAnnulus_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):
    (∫⁻x,positiveAnnulus K R F x)=angularMass K*(∫⁻x,F x):=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  have hm:Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2)):=
    hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))
  unfold positiveAnnulus
  rw [←lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable]
  have he:∀p:Circle×ℝ,(∫⁻x:Plane,F (x-annulusShift R p))=∫⁻x,F x:=
    fun p=>lintegral_sub_right_eq_self (μ:=volume) F _
  simp_rw [he]
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]

theorem actual_positive_annular_vector_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)≤(angularMass K)^2*(∫⁻x,vectorPosSq f x):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have h:∀i,(∫⁻x,(T i x)^2)≤(angularMass K)^2*(∫⁻x,(f i x)^2):=by
    intro i
    have hPt:=fun x=>positiveAnnulus_square_majorize hmK hK (r i) (hf i) x
    refine (lintegral_mono hPt).trans_eq ?_
    rw [lintegral_const_mul _ (positiveAnnulus_measurable hmK hK _ ((hf i).pow_const (2:ℕ))),
      actual_positiveAnnulus_mass hmK hK _ ((hf i).pow_const (2:ℕ))]
    ring
  unfold vectorPosSq
  rw [lintegral_finsetSum _ (fun i _=>(ht i).pow_const (2:ℕ)),
    lintegral_finsetSum _ (fun i _=>(hf i).pow_const (2:ℕ)),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>h i

def positiveAnnularVectorC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  if 2<p then (vectorAnnularHighC K (p/2))^(p/2)
  else if p<2 then (vectorAnnularHighC K (p/(p-1)/2))^(p/2)
  else (angularMass K)^2

theorem actual_positive_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hp:1<p):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  unfold positiveAnnularVectorC
  split_ifs with h h'
  · exact actual_positive_annular_vector_above_two hmK hK r hr f hf hM hM0 (by linarith)
  · exact actual_positive_annular_vector_below_two hmK hK r hr f hf hM hM0 hp h'
  · have he:p=2:=by linarith
    rw [he,show (2:ℝ)/2=1 by norm_num]
    simp only [ENNReal.rpow_one]
    exact actual_positive_annular_vector_two hmK hK r f hf
/-- Actual complex rough-annulus vector Lp bound at *all* p>1,
independent of finite number of scales and actual choices of radii.
No cancellation or angular L² hypothesis is needed. -/
theorem actual_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hp:1<p):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x;unfold vectorSq vectorPosSq
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' (actualAnnulusAt_norm_majorize hmK hK _ (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324

end

/-! ## R324.ActualShortAbsVectorLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {I:Type*}[Fintype I]
def shortAbsAmplitude (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
lemma shortAbsAmplitude_measurable {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (shortAbsAmplitude K R f):=by
  unfold shortAbsAmplitude
  have hMe:Measurable (fun p:Plane×ℝ=>ENNReal.ofReal ‖circularConvolution K (R*p.2) f p.1‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)).norm.ennreal_ofReal
  exact hMe.lintegral_prod_right'

lemma shortAbsAmplitude_positive_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    shortAbsAmplitude K R f x≤ positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=angularAbsMeasure K
  letI:=angularAbsMeasure_finite hmK hK
  let T:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmT:Measurable T:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hPt:∀t,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖≤∫⁻z,T (z,t) ∂ν:=by
    intro t
    unfold circularConvolution shiftConvolution
    have hN:=enorm_integral_le_lintegral_enorm (μ:=circleProb) (fun z=>K z*f (x-circularShift (R*t) z))
    rw [←ofReal_norm] at hN
    refine hN.trans_eq ?_
    have hMe:Measurable (fun z=>T (z,t)):=hmT.comp (measurable_id.prodMk measurable_const)
    rw [show (∫⁻z,T (z,t) ∂ν)=(∫⁻z,ENNReal.ofReal ‖K z‖*T (z,t) ∂circleProb) from
      lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hMe]
    apply lintegral_congr
    intro z
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  unfold shortAbsAmplitude positiveAnnulus
  refine (lintegral_mono hPt).trans_eq ?_
  exact (lintegral_prod_symm _ hmT.aemeasurable).symm
lemma shortAbsAmplitude_sq_le_energy {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    (shortAbsAmplitude K R f x)^2≤2*spatialCircularEnergy K R f x:=by
  let η:=radialUnitMeasure
  let F:=fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
  have hmF:Measurable F:=((circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  have h:=lintegral_power_le_mass η F hmF (p:=2) (by norm_num)
  rw [show η univ=1 from radialUnitMeasure_mass,ENNReal.one_rpow,one_mul,
    ] at h
  have h':(∫⁻t,F t ∂η)^2≤∫⁻t,(F t)^2 ∂η:=by simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
  refine h'.trans ?_
  unfold spatialCircularEnergy radialSquare
  have hmE:Measurable (fun t:ℝ=>radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=
    radialEnergyWeight_measurable.mul (((circularConvolution_joint_measurable hmK hmf).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.pow_const (2:ℕ) |>.ennreal_ofReal)
  rw [←lintegral_const_mul _ hmE]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (1:ℝ) 2))] with t ht
  unfold F radialEnergyWeight
  rw [←ENNReal.ofReal_pow (norm_nonneg _),←mul_assoc]
  apply le_mul_of_one_le_left'
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_mul_inv_iff₀ (by linarith [ht.1]:0<t)).2 (by linarith [ht.2]))

theorem actual_short_abs_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hp:1<p):
    (∫⁻x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x
    apply Finset.sum_le_sum
    intro i hi
    exact pow_le_pow_left' (shortAbsAmplitude_positive_le hmK hK (r i) (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324

end

/-! ## R324.ActualShortOffsetGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
def shortQReal:ℝ:=(2:ℝ)^(-1/8:ℝ)
lemma shortQReal_pos:0<shortQReal:=by unfold shortQReal;positivity
lemma shortQReal_le_one:shortQReal≤1:=by
  unfold shortQReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma shortQReal_ge_half:(1/2:ℝ)≤ shortQReal:=by
  unfold shortQReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/8:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma shortQReal_signed_le_distance (j c:ℤ):shortQReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ shortQReal_pos shortQReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:shortQReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) shortQReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr shortQReal_pos.le) hq _)

def shortOffsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((8*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h)

lemma shortOffsetFactor_nonneg (m:ℕ)(h:ℤ):0≤ shortOffsetFactor m h:=bot_le

lemma short_high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    circularEnergyRatio^((j-k).toNat)≤ ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:shortQReal^l=shortQReal^h*shortQReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ shortQReal_pos.ne',hl]
    congr 1
    omega
  have hm:shortQReal^l≤ shortQReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (shortQReal_signed_le_distance j (k+h)) (zpow_nonneg shortQReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow shortQReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma short_high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:shortQReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using shortQReal_ge_half) _
  have hR:1≤ shortQReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem short_dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤ A)
    (hL:∀j,j < k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat)):
    a j≤2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [shortOffsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_right (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_right (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [shortOffsetFactor,if_neg hNeg]
    by_cases hm:h < ((8*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_right (short_high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=short_high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324

end

/-! ## R324.ActualShortOffsetL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_short_offset_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤
      512*A*shortOffsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤ frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let E:=fun j:ℤ=>ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)
  have hU:∀j,E j≤ A:=fun _=>(circularEnergy_uniform hK hξp).trans hLA
  have hL:∀j,j<k→E j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=
    fun j hj=>(circularEnergy_relative_low hK hZero hξp hk2 hj).trans (mul_le_mul_left hLA _)
  have hR:∀j,k≤ j→E j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat):=
    fun j hj=>(circularEnergy_relative_high hmK hK hξp hk1 hj).trans (mul_le_mul_left hAtom _)
  have hPt:∀j,E j*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤128*A*shortOffsetFactor m h*halfGeom^dyadicDistance j (k+h):=by
    intro j
    let d:=dyadicDistance j (k+h)
    have hd:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;congr 1;ring
    have hE:=short_dyadic_envelope_transport E A m k h j hU hL hR
    have hD:ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤64*halfGeom^(4*d):=by
      have hB:=pow_le_pow_left₀ (heatPhiDiff_nonneg _ _) (heatPhiDiff_geometric hξp hC (j-h)) 2
      rw [hd,mul_pow,←pow_mul,show (2*d)*2=4*d by omega] at hB
      refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      norm_num [halfGeom]
    refine (mul_le_mul' hE hD).trans ?_
    change 2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^d*(64*halfGeom^(4*d))≤128*A*shortOffsetFactor m h*halfGeom^d
    have he:(2:ℝ≥0∞)^d*halfGeom^(4*d)=(halfGeom^d)^3:=by
      unfold halfGeom
      rw [show 4*d=d+3*d by omega,pow_add,←mul_assoc,←mul_pow,show (2:ℝ≥0∞)*2⁻¹=1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul,←pow_mul,mul_comm 3 d]
    calc
      _=128*A*shortOffsetFactor m h*((2:ℝ≥0∞)^d*halfGeom^(4*d)):=by ring
      _≤_:=by
        rw [he,←pow_mul]
        exact mul_le_mul_right (halfGeom_pow_le (by omega)) _
  exact (centered_geometric_sum _ (128*A*shortOffsetFactor m h) _ S hPt).trans_eq (by ring)

theorem actual_short_offset_L2_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:=fun j x=>spatialCircularEnergy K ((2:ℝ)^j) (heatDifference (j-h) f) x
  let F:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  let W:=fun j ξ=>frequencyCircularEnergy K ((2:ℝ)^j) ξ*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)
  have hmE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK (hf.heatDifference _).continuous.measurable _
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmW:∀j,Measurable (W j):=by
    intro j
    have hM:Measurable (heatPhiDiff (j-h)):=by unfold heatPhiDiff heatPhi frequencySize;fun_prop
    exact (frequencyCircularEnergy_measurable hmK _).mul ((hM.pow_const (2:ℕ)).ennreal_ofReal)
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=by
    intro j
    unfold E
    rw [actual_circular_energy_parseval_class hmK hK (hf.heatDifference _) _]
    apply lintegral_congr
    intro ξ
    rw [actual_heatDifference_fourier _ hf,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),
      mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    unfold W F
    ring
  have hPt:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤2*∑j∈S,E j x:=by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>shortAbsAmplitude_sq_le_energy hmK _ (hf.heatDifference _).continuous.measurable x
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hmE j)),lintegral_finsetSum _ (fun j _=>hmE j)]
  simp_rw [hEq]
  rw [←lintegral_finsetSum (f:=fun j ξ=>W j ξ*F ξ) _ (fun j _=>(hmW j).mul hmF)]
  have hB:∀ξ,(∑j∈S,W j ξ*F ξ)≤(512*A*shortOffsetFactor m h)*F ξ:=by
    intro ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_left
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact actual_short_offset_symbol_sum hmK hK hZero m A hLA hAtom S h ξ
  refine (mul_le_mul_right (lintegral_mono hB) _).trans_eq ?_
  rw [lintegral_const_mul _ hmF,←fourierFunction_parseval hf]
  ring
end
end R324

end

/-! ## R324.ActualAnnulusAELimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- A.e. convergence transfers through actual finite integrable weighted
translation averages for uniformly bounded measurable inputs. The
null set is handled in the joint parameter/spatial measure. -/
theorem actual_shiftConvolution_ae_limit {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hLim:∀ᵐx:Plane∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>shiftConvolution ν w z (g n) x) atTop (𝓝 (shiftConvolution ν w z f x)):=by
  let E:=fun x:Plane=>Tendsto (fun n=>g n x) atTop (𝓝 (f x))
  have hE:MeasurableSet {x|E x}:=measurableSet_tendsto_fun hmg hmf
  have hP:∀p:P,∀ᵐx:Plane∂volume,E (x-z p):=by
    intro p
    have hMap:Measure.map (fun x:Plane=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z p)
    have hh:∀ᵐx:Plane ∂Measure.map (fun x:Plane=>x-z p) volume,E x:=by simpa only [hMap] using hLim
    exact (ae_map_iff (by fun_prop) hE).mp hh
  have hEM:MeasurableSet {p:Plane×P|E (p.1-z p.2)}:=
    (measurable_fst.sub (hmz.comp measurable_snd)) hE
  have hAP:∀ᵐx:Plane∂volume,∀ᵐp∂ν,E (x-z p):=
    (Measure.ae_ae_comm hEM).mpr (Eventually.of_forall hP)
  filter_upwards [hAP] with x hx
  unfold shiftConvolution
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖w p‖*M)
  · intro n
    exact (hmw.mul ((hmg n).comp (measurable_const.sub hmz))).aestronglyMeasurable
  · exact hw.norm.mul_const M
  · intro n
    exact Eventually.of_forall fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM n _) (norm_nonneg _)
  · exact hx.mono fun p hp=>hp.const_mul (w p)

def physicalAnnulusMeasure (u v:ℝ):Measure (Circle×ℝ):=circleProb.prod (volume.restrict (Set.Ioc u v))
def physicalAnnulusShift (p:Circle×ℝ):Plane:=circularShift p.2 p.1
lemma physicalAnnulusShift_measurable:Measurable physicalAnnulusShift:=
  circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
lemma physicalAnnulusWeight_integrable {K:Circle→ℂ}(hK:Integrable K circleProb){u v:ℝ}(hu:0<u):
    Integrable (annulusWeight K) (physicalAnnulusMeasure u v):=by
  have hI:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Set.Ioc u v)):=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖ ≤ u⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  exact hK.mul_prod hI
lemma actual_physicalAnnulus_eq_shift {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u)(x:Plane):
    euclideanPlaneAnnulus K f u v x=shiftConvolution (physicalAnnulusMeasure u v) (annulusWeight K) physicalAnnulusShift f x:=by
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-physicalAnnulusShift p))
      (physicalAnnulusMeasure u v):=by
    simpa only [mul_comm,Function.comp_def,Pi.sub_apply] using (physicalAnnulusWeight_integrable hK (v:=v) hu).bdd_mul_uniform
      (hmf.comp (measurable_const.sub physicalAnnulusShift_measurable)).aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold shiftConvolution physicalAnnulusMeasure
  rw [integral_prod_symm _ hi]
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  unfold annulusWeight physicalAnnulusShift
  ring
theorem actual_inputMollified_annulus_ae_limit {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>euclideanPlaneAnnulus K (inputMollified f n) u v x) atTop
      (𝓝 (euclideanPlaneAnnulus K f u v x)):=by
  let ν:=physicalAnnulusMeasure u v
  haveI:SigmaFinite ν:=by unfold ν physicalAnnulusMeasure;infer_instance
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤ M:=fun n x=>inputMollified_bound hmf hM n x
  have h:=actual_shiftConvolution_ae_limit ν (annulusWeight_measurable hmK) (physicalAnnulusWeight_integrable hK hu)
    physicalAnnulusShift_measurable (inputMollified f) f hg hmf hBound (actual_inputMollified_ae_tendsto hmf hM)
  filter_upwards [h] with x hx
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK (hg _) (hBound _) hu x,actual_physicalAnnulus_eq_shift hmK hK hmf hM hu x]
  exact hx
end
end R324

end

/-! ## R324.ActualShortOffsetAELimit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000

lemma heatConvolution_measurable_actual (v:ℝ≥0){f:Plane→ℂ}(hm:Measurable f):Measurable (heatConvolution v f):=by
  unfold heatConvolution
  have hM:Measurable (fun p:Plane×Plane=>f (p.1-p.2)):=hm.comp (measurable_fst.sub measurable_snd)
  exact hM.stronglyMeasurable.integral_prod_right'.measurable
lemma heatDifference_measurable_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f):Measurable (heatDifference j f):=
  (heatConvolution_measurable_actual _ hm).sub (heatConvolution_measurable_actual _ hm)
lemma heatDifference_bound_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    ‖heatDifference j f x‖≤2*M:=by
  have h1:=heatConvolution_bound (heatScale j) hm hM x
  have h2:=heatConvolution_bound (heatScale (j+1)) hm hM x
  exact (norm_sub_le _ _).trans (by linarith)
lemma actual_heatDifference_ae_limit (j:ℤ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatDifference j (g n) x) atTop (𝓝 (heatDifference j f x)):=by
  have h:∀v:ℝ≥0,∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatConvolution v (g n) x) atTop (𝓝 (heatConvolution v f x)):=by
    intro v
    simp_rw [heatConvolution_eq_shift]
    exact actual_shiftConvolution_ae_limit (planeGaussian v) measurable_const (integrable_const _) measurable_id g f hmg hmf hM hLim
  filter_upwards [h (heatScale j),h (heatScale (j+1))] with x h1 h2
  exact h1.sub h2

lemma shortAbsAmplitude_eq_integral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    shortAbsAmplitude K R f x=ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,‖circularConvolution K (R*t) f x‖):=by
  let η:=radialUnitMeasure
  have hm:Measurable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm
  have hi:Integrable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖) η:=by
    apply (integrable_const (M*(∫z,‖K z‖ ∂circleProb))).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ f hK (circularShift_measurable _) hmf hM _
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _)).symm
theorem actual_shortAbsAmplitude_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤ M)(hMf:∀x,‖f x‖≤ M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>shortAbsAmplitude K R (g n) x) atTop (𝓝 (shortAbsAmplitude K R f x)):=by
  let η:=radialUnitMeasure
  let C:=fun n (p:ℝ×Plane)=>circularConvolution K (R*p.1) (g n) p.2
  let D:=fun p:ℝ×Plane=>circularConvolution K (R*p.1) f p.2
  have hmC:∀n,Measurable (C n):=fun n=>(circularConvolution_joint_measurable hmK (hmg n)).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hmD:Measurable D:=(circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hEach:∀t:ℝ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    fun t=>actual_shiftConvolution_ae_limit circleProb hmK hK (circularShift_measurable (R*t)) g f hmg hmf hM hLim
  have hSet:MeasurableSet {p:ℝ×Plane|Tendsto (fun n=>C n p) atTop (𝓝 (D p))}:=measurableSet_tendsto_fun hmC hmD
  have hJoint:∀ᵐx:Plane ∂volume,∀ᵐt:ℝ ∂η,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    (Measure.ae_ae_comm hSet).mp (Eventually.of_forall hEach)
  filter_upwards [hJoint] with x hx
  have heG:∀n,shortAbsAmplitude K R (g n) x=ENNReal.ofReal (∫t,‖C n (t,x)‖ ∂η):=
    fun n=>shortAbsAmplitude_eq_integral hmK hK R (hmg n) (hM n) x
  have heF:shortAbsAmplitude K R f x=ENNReal.ofReal (∫t,‖D (t,x)‖ ∂η):=
    shortAbsAmplitude_eq_integral hmK hK R hmf hMf x
  simp_rw [heG,heF]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>M*(∫z,‖K z‖ ∂circleProb))
  · intro n;exact ((hmC n).comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ (g n) hK (circularShift_measurable _) (hmg n) (hM n) _
  · exact hx.mono fun t ht=>ht.norm

theorem actual_short_offset_L2_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤ A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let g:=inputMollified f
  have hg:∀n,Measurable (g n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hMg:∀n x,‖g n x‖≤ M:=fun n x=>inputMollified_bound hmf hM n x
  have hLim:=actual_inputMollified_ae_tendsto hmf hM
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto
      (fun n=>shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x) atTop
      (𝓝 (shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)):=by
    intro j
    exact actual_shortAbsAmplitude_ae_limit hmK hK _ _ _
      (fun n=>heatDifference_measurable_actual _ (hg n)) (heatDifference_measurable_actual _ hmf)
      (fun n=>heatDifference_bound_actual _ (hg n) (hMg n)) (heatDifference_bound_actual _ hmf hM)
      (actual_heatDifference_ae_limit (j-h) g f hg hmf hMg hLim)
  have hAll:=ae_all_iff.mpr hEach
  let F:=fun n x=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x)^2
  have hmF:∀n,Measurable (F n):=fun n=>Finset.measurable_sum _ (fun j _=>
    (shortAbsAmplitude_measurable hmK _ (heatDifference_measurable_actual _ (hg n))).pow_const (2:ℕ))
  have hP:∀ᵐx:Plane ∂volume,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤ liminf (fun n=>F n x) atTop:=by
    filter_upwards [hAll] with x hx
    have hT:Tendsto (fun n=>F n x) atTop
        (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)):=tendsto_finsetSum _ (fun j _=>by
          have ht:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hx j)
          simpa [ENNReal.rpow_natCast,Function.comp_def] using ht)
    exact hT.liminf_eq.ge
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    intro n
    exact (actual_short_offset_L2_class hmK hK hZero m A hLA hAtom S h
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n))).trans
      (mul_le_mul_right (actual_inputMollified_L2_contraction hmf n) _)
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324

end
