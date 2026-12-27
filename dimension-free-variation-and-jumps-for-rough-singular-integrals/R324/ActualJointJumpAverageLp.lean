module

public import R324.ActualFiniteMinkowski
public import R324.ActualPositiveDualLp
public import R324.ActualJumpPerturbation

/-! ## R324.ActualHeatPairSynthesisLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def heatSqC (p:ℝ):ℝ≥0∞:=2*2^(p/2)*heatAdaptiveLpC p
lemma heatSqC_finite {p:ℝ}(hp:1<p):heatSqC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (heatAdaptiveLpC_ne_top p)

theorem actual_heatPair_synthesis_Lp (u v:ℝ≥0)(huv:u≤v)(hv:v≤4*u)(S:Finset ℤ)
    (g:ℤ→Plane→ℂ)(hg:∀j,BoundedData volume (g j)){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖∑j∈S,heatPairDifference u v j (g j) x‖^p))≤
      (heatSqC (p/(p-1)))^(p/(p/(p-1)))*(∫⁻x,(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(p/2)):=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let F:=fun x=>∑j∈S,heatPairDifference u v j (g j) x
  have hF:BoundedData volume F:=BoundedData.sum_plane S _ (fun j=>(hg j).heatPair u v j)
  let A:=fun x=>(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(1/2:ℝ)
  let D:ℝ≥0∞:=(∫⁻x,(A x)^p)^(1/p)*(heatSqC s)^(1/s)
  have hmA:Measurable A:=(Finset.measurable_sum _ (fun j _=>((hg j).1.norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
  have hD:∀h:Plane→ℂ,BoundedData volume h→ENNReal.ofReal ‖∫x,F x*conj (h x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖h x‖^s))^(1/s):=by
    intro h hh
    obtain ⟨hmh,hih,N,hN,hBh⟩:=hh
    let e:=fun j=>heatPairDifference u v j h
    have he:∀j,BoundedData volume (e j):=fun j=>(show BoundedData volume h from ⟨hmh,hih,N,hN,hBh⟩).heatPair _ _ _
    let B:=fun x=>(∑j∈S,ENNReal.ofReal (‖e j x‖^2))^(1/2:ℝ)
    have hmB:Measurable B:=(Finset.measurable_sum _ (fun j _=>((he j).1.norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
    have hI:∀j,Integrable (fun x=>heatPairDifference u v j (g j) x*conj (h x)):=by
      intro j
      simpa only [mul_comm,Function.comp_apply] using ((hg j).heatPair u v j).2.1.bdd_mul_uniform (Complex.continuous_conj.measurable.comp hmh).aestronglyMeasurable ⟨N,fun x=>by simpa using hBh x⟩
    have hI':∀j,Integrable (fun x=>g j x*conj (e j x)):=by
      intro j
      obtain ⟨hm,hi,M,hM,hBb⟩:=he j
      simpa only [mul_comm,Function.comp_apply] using (hg j).2.1.bdd_mul_uniform (Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable ⟨M,fun x=>by simpa using hBb x⟩
    have hSwap:(∫x,F x*conj (h x))=∫x,∑j∈S,g j x*conj (e j x):=by
      unfold F
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun j _=>hI j),integral_finsetSum _ (fun j _=>hI' j)]
      apply Finset.sum_congr rfl
      intro j hj
      exact actual_heatPair_pairing u v j (hg j) ⟨hmh,hih,N,hN,hBh⟩
    rw [hSwap,ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hPt:∀x,‖∑j∈S,g j x*conj (e j x)‖ₑ≤A x*B x:=by
      intro x
      rw [←ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      simp_rw [norm_mul,Complex.norm_conj,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ENNReal.ofReal_mul (norm_nonneg _)]
      have hC:=vectorPosSq_cauchy (fun (j:↥S) x=>ENNReal.ofReal ‖g j.val x‖) (fun (j:↥S) x=>ENNReal.ofReal ‖e j.val x‖) x
      unfold vectorPosSq at hC
      simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)] at hC
      have h1:(∑j:↥S,ENNReal.ofReal ‖g j.val x‖*ENNReal.ofReal ‖e j.val x‖)=
          ∑j∈S,ENNReal.ofReal ‖g j x‖*ENNReal.ofReal ‖e j x‖:=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal ‖g j x‖*ENNReal.ofReal ‖e j x‖)
      have h2:(∑j:↥S,ENNReal.ofReal (‖g j.val x‖^2))=∑j∈S,ENNReal.ofReal (‖g j x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))
      have h3:(∑j:↥S,ENNReal.ofReal (‖e j.val x‖^2))=∑j∈S,ENNReal.ofReal (‖e j x‖^2):=Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖e j x‖^2))
      rw [h1,h2,h3] at hC
      exact hC
    refine (lintegral_mono hPt).trans ?_
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp) hmA.aemeasurable hmB.aemeasurable
    change (∫⁻x,A x*B x)≤(∫⁻x,(A x)^p)^(1/p)*(∫⁻x,(B x)^s)^(1/s) at hHold
    refine hHold.trans ?_
    have hSq:=actual_heatPairDifference_square_Lp u v huv hv S hmh hih hBh hs
    have hB' : (∫⁻x,(B x)^s)≤heatSqC s*(∫⁻x,ENNReal.ofReal (‖h x‖^s)):=by
      unfold B heatSqC
      simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*s=s/2 by ring]
      exact hSq
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hB' (by positivity)) _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have hEst:=actual_complex_scalar_dual hF.1 hF.2.2.choose_spec.2 hp D hD
  refine hEst.trans_eq ?_
  unfold D A
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,mul_comm]
  congr 2
  ring
end
end R324

end

/-! ## R324.ActualHeatAnnulusCommute -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma BoundedData.annulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (actualAnnulusAt K R f):=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hmW:=annulusWeight_measurable hmK
  have hW:=annulusWeight_integrable hmK hK
  have hS:=annulusShift_measurable R
  refine ⟨actualAnnulusAt_measurable hmK hK R hmf,shiftConvolution_integrable _ hmW hW hS hmf hif,
    M*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure),by positivity,
    shiftConvolution_bound _ _ _ _ hW hS hmf hB⟩
lemma heat_annulus_commute_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)(t:ℝ≥0)
    {f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatConvolution t (actualAnnulusAt K R f) x=actualAnnulusAt K R (heatConvolution t f) x:=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let ν:=planeGaussian t
  let W:=annulusWeight K
  let z:=annulusShift R
  let A:=fun p:Plane×(Circle×ℝ)=>W p.2*f (x-p.1-z p.2)
  have hmW:=annulusWeight_measurable hmK
  have hW:=annulusWeight_integrable hmK hK
  have hz:=annulusShift_measurable R
  have hW2:Integrable (fun p:Plane×(Circle×ℝ)=>W p.2) (ν.prod annulusParamMeasure):=by
    apply (integrable_prod_iff (hmW.comp measurable_snd).aestronglyMeasurable).2
    exact ⟨Eventually.of_forall fun _=>hW,integrable_const (μ:=ν) (∫p,‖W p‖ ∂annulusParamMeasure)⟩
  have hmF:Measurable (fun p:Plane×(Circle×ℝ)=>f (x-p.1-z p.2)):=
    hmf.comp ((measurable_const.sub measurable_fst).sub (hz.comp measurable_snd))
  have hI:Integrable A (ν.prod annulusParamMeasure):=by
    simpa [A,mul_comm] using hW2.bdd_mul_uniform hmF.aestronglyMeasurable ⟨M,fun p=>hB _⟩
  calc
    _=∫y,(∫p,A (y,p) ∂annulusParamMeasure) ∂ν:=rfl
    _=∫p,∫y,A (y,p) ∂ν ∂annulusParamMeasure:=by
      rw [←integral_prod _ hI,integral_prod_symm _ hI]
    _=_:=by
      unfold actualAnnulusAt shiftConvolution
      apply integral_congr_ae (Eventually.of_forall _)
      intro p
      change (∫y,W p*f (x-y-z p) ∂ν)=W p*heatConvolution t f (x-z p)
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae (Eventually.of_forall _)
      intro y
      congr 1
      abel
lemma annulus_input_sub_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    actualAnnulusAt K R (f-g) x=actualAnnulusAt K R f x-actualAnnulusAt K R g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  let W:=annulusWeight K
  let z:=annulusShift R
  have hW:=annulusWeight_integrable hmK hK
  have hz:=annulusShift_measurable R
  have hIf:Integrable (fun p=>W p*f (x-z p)) annulusParamMeasure:=by
    simpa only [mul_comm,Function.comp_apply] using hW.bdd_mul_uniform (hmf.comp (measurable_const.fun_sub hz)).aestronglyMeasurable ⟨M,fun p=>hBf _⟩
  have hIg:Integrable (fun p=>W p*g (x-z p)) annulusParamMeasure:=by
    simpa only [mul_comm,Function.comp_apply] using hW.bdd_mul_uniform (hmg.comp (measurable_const.fun_sub hz)).aestronglyMeasurable ⟨N,fun p=>hBg _⟩
  unfold actualAnnulusAt shiftConvolution
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub hIf hIg
lemma heatPair_annulus_commute {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    (u v:ℝ≥0)(j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatPairDifference u v j (actualAnnulusAt K R f) x=actualAnnulusAt K R (heatPairDifference u v j f) x:=by
  unfold heatPairDifference
  rw [heat_annulus_commute_actual hmK hK R _ hf,heat_annulus_commute_actual hmK hK R _ hf]
  symm
  exact annulus_input_sub_actual hmK hK R (hf.heat _) (hf.heat _) x
end
end R324

end

/-! ## R324.ActualGaussianVarianceDifference -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def gaussianRadialPDF (t r:ℝ):ℝ:=(2*π*t)⁻¹*Real.exp (-r/(2*t))
lemma gaussianRadialPDF_nonneg {t:ℝ}(ht:0≤t)(r:ℝ):0≤gaussianRadialPDF t r:=by unfold gaussianRadialPDF;positivity
lemma gaussianRadialPDF_pos {t:ℝ}(ht:0<t)(r:ℝ):0<gaussianRadialPDF t r:=by unfold gaussianRadialPDF;positivity
lemma gaussianRadialPDF_ratio_left {u v r:ℝ}(hu:0<u)(hv:u≤v):
    gaussianRadialPDF u r=gaussianRadialPDF (2*v) r*
      (2*(1+(v-u)/u)*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by
  have hv0:0<v:=hu.trans_le hv
  have hπ:π≠0:=Real.pi_pos.ne'
  unfold gaussianRadialPDF
  have hc:(2*π*(2*v))⁻¹*(2*(1+(v-u)/u))=(2*π*u)⁻¹:=by field_simp [hu.ne',hv0.ne',hπ] <;> ring
  calc
    _=(2*π*u)⁻¹*(Real.exp (-r/(2*(2*v)))*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      field_simp [hu.ne',hv0.ne'] <;> ring
    _=((2*π*(2*v))⁻¹*(2*(1+(v-u)/u)))*(Real.exp (-r/(2*(2*v)))*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by rw [hc]
    _=_:=by ring
lemma gaussianRadialPDF_ratio_right {v r:ℝ}(hv:0<v):
    gaussianRadialPDF v r=gaussianRadialPDF (2*v) r*(2*Real.exp (-r/(4*v))):=by
  unfold gaussianRadialPDF
  rw [show -r/(2*v)=-r/(2*(2*v))+(-r/(4*v)) by field_simp;ring,Real.exp_add]
  field_simp [hv.ne',Real.pi_pos.ne'] <;> ring
lemma exp_neg_deficit {x:ℝ}(hx:0≤x):1-Real.exp (-x)≤x:=by
  linarith [Real.add_one_le_exp (-x)]
lemma nonneg_mul_exp_neg_le_one {x:ℝ}(hx:0≤x):x*Real.exp (-x)≤1:=by
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp x])
/-- True Gaussian density difference, with linear relative variance
loss and a single broadened Gaussian. No derivative premise. -/
theorem actual_gaussianRadialPDF_difference {u v r:ℝ}(hu:0<u)(hv:u≤v)(hr:0≤r):
    |gaussianRadialPDF u r-gaussianRadialPDF v r|≤6*((v-u)/u)*gaussianRadialPDF (2*v) r:=by
  have hv0:0<v:=hu.trans_le hv
  let d:ℝ:=(v-u)/u
  let z:ℝ:=r/(4*v)
  have hd:0≤d:=div_nonneg (sub_nonneg.mpr hv) hu.le
  have hz:0≤z:=div_nonneg hr (by positivity)
  let a:=Real.exp (-2*d*z)
  let b:=Real.exp (-z)
  have ha:0≤a:=Real.exp_nonneg _
  have hb:0≤b:=Real.exp_nonneg _
  have ha1:a≤1:=Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hd hz])
  have hb1:b≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hDef:1-a≤2*d*z:=by unfold a;simpa [neg_mul] using exp_neg_deficit (show 0≤2*d*z by positivity)
  have hA:|(1+d)*a-1|≤d+2*d*z:=by
    rw [show (1+d)*a-1=d*a+(a-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hd ha),abs_of_nonpos (sub_nonpos.mpr ha1)]
    have hDa:=mul_le_mul_of_nonneg_left ha1 hd
    linarith
  have hB:z*b≤1:=nonneg_mul_exp_neg_le_one hz
  have hC:0≤gaussianRadialPDF (2*v) r:=gaussianRadialPDF_nonneg (by positivity) _
  rw [gaussianRadialPDF_ratio_left hu hv,gaussianRadialPDF_ratio_right hv0]
  rw [show -r/(4*v)=-z by unfold z;ring]
  change |gaussianRadialPDF (2*v) r*(2*(1+d)*b*a)-gaussianRadialPDF (2*v) r*(2*b)|≤_
  rw [show gaussianRadialPDF (2*v) r*(2*(1+d)*b*a)-gaussianRadialPDF (2*v) r*(2*b)=
    (2*b*gaussianRadialPDF (2*v) r)*((1+d)*a-1) by ring,
    abs_mul,abs_of_nonneg (by positivity:0≤2*b*gaussianRadialPDF (2*v) r)]
  refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
  have he:2*b*(d+2*d*z)≤6*d:=by
    have hbD:=mul_le_mul_of_nonneg_right hb1 hd
    have hzD:=mul_le_mul_of_nonneg_right hB hd
    nlinarith only [hbD,hzD]
  calc
    _=gaussianRadialPDF (2*v) r*(2*b*(d+2*d*z)):=by ring
    _≤gaussianRadialPDF (2*v) r*(6*d):=mul_le_mul_of_nonneg_left he hC
    _=_:=by unfold d;ring
end
end R324

end

/-! ## R324.ActualGaussianDensityReceiver -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def gaussianProductPDF (t:ℝ≥0)(p:ℝ×ℝ):ℝ:=gaussianRadialPDF (t:ℝ) (p.1^2+p.2^2)
lemma gaussianProductPDF_nonneg (t:ℝ≥0)(p:ℝ×ℝ):0≤gaussianProductPDF t p:=gaussianRadialPDF_nonneg t.coe_nonneg _
lemma gaussianProductPDF_measurable (t:ℝ≥0):Measurable (gaussianProductPDF t):=by unfold gaussianProductPDF gaussianRadialPDF;fun_prop
lemma gaussianProductPDF_eq {t:ℝ≥0}(ht:t≠0)(p:ℝ×ℝ):
    gaussianPDFReal 0 t p.1*gaussianPDFReal 0 t p.2=gaussianProductPDF t p:=by
  unfold gaussianPDFReal gaussianProductPDF gaussianRadialPDF
  simp only [sub_zero]
  rw [show ((√(2*π*(t:ℝ)))⁻¹*Real.exp (-p.1^2/(2*(t:ℝ))))*
     ((√(2*π*(t:ℝ)))⁻¹*Real.exp (-p.2^2/(2*(t:ℝ))))=
      ((√(2*π*(t:ℝ)))⁻¹)^2*(Real.exp (-p.1^2/(2*(t:ℝ)))*Real.exp (-p.2^2/(2*(t:ℝ)))) by ring,
    inv_pow,Real.sq_sqrt (by positivity),←Real.exp_add]
  congr 2
  ring
lemma gaussianProduct_measure_eq {t:ℝ≥0}(ht:t≠0):
    (gaussianReal 0 t).prod (gaussianReal 0 t)=(volume:Measure (ℝ×ℝ)).withDensity (fun p=>ENNReal.ofReal (gaussianProductPDF t p)):=by
  rw [gaussianReal_of_var_ne_zero 0 ht,prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  funext p
  unfold gaussianPDF
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),gaussianProductPDF_eq ht p]
lemma gaussianProductPDF_integrable {t:ℝ≥0}(ht:t≠0):Integrable (gaussianProductPDF t):=by
  have hI:Integrable (fun p:ℝ×ℝ=>gaussianPDFReal 0 t p.1*gaussianPDFReal 0 t p.2):=
    (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)
  simpa only [gaussianProductPDF_eq ht] using hI
lemma heatConvolution_density {t:ℝ≥0}(ht:t≠0){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    heatConvolution t f x=∫p:ℝ×ℝ,(gaussianProductPDF t p:ℂ)*f (x-gaussianCoords p):=by
  unfold heatConvolution planeGaussian
  have hm:Measurable (fun z:Plane=>f (x-z)):=hmf.comp (measurable_const.sub measurable_id)
  rw [integral_map gaussianCoords_measurable.aemeasurable hm.aestronglyMeasurable,
    gaussianProduct_measure_eq ht,integral_withDensity_eq_integral_toReal_smul (gaussianProductPDF_measurable t).ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p
  rw [ENNReal.toReal_ofReal (gaussianProductPDF_nonneg _ _),Complex.real_smul]
def positiveHeat (t:ℝ≥0)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=∫⁻z,F (x-z) ∂planeGaussian t
lemma positiveHeat_measurable (t:ℝ≥0){F:Plane→ℝ≥0∞}(hmF:Measurable F):Measurable (positiveHeat t F):=
  (hmF.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
lemma positiveHeat_density {t:ℝ≥0}(ht:t≠0){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    positiveHeat t F x=∫⁻p:ℝ×ℝ,ENNReal.ofReal (gaussianProductPDF t p)*F (x-gaussianCoords p):=by
  unfold positiveHeat planeGaussian
  have hm:Measurable (fun z:Plane=>F (x-z)):=hmF.comp (measurable_const.sub measurable_id)
  rw [lintegral_map hm gaussianCoords_measurable,gaussianProduct_measure_eq ht]
  have hm':Measurable (fun p:ℝ×ℝ=>F (x-gaussianCoords p)):=hmF.comp (measurable_const.sub gaussianCoords_measurable)
  exact lintegral_withDensity_eq_lintegral_mul _ (gaussianProductPDF_measurable t).ennreal_ofReal hm' 
theorem actual_heat_variance_difference_majorant {u v:ℝ≥0}(hu:0<u)(hv:u≤v){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    ENNReal.ofReal ‖heatConvolution u f x-heatConvolution v f x‖≤
      ENNReal.ofReal (6*(((v:ℝ)-(u:ℝ))/(u:ℝ)))*positiveHeat (2*v) (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  have hv0:0<v:=hu.trans_le hv
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hmF:Measurable (fun y:Plane=>ENNReal.ofReal ‖f y‖):=hmf.norm.ennreal_ofReal
  have hI:∀t:ℝ≥0,t≠0→Integrable (fun p:ℝ×ℝ=>(gaussianProductPDF t p:ℂ)*f (x-gaussianCoords p)):=by
    intro t ht
    have hD:Integrable (fun p:ℝ×ℝ=>(gaussianProductPDF t p:ℂ)):= (gaussianProductPDF_integrable ht).ofReal
    simpa only [mul_comm,Function.comp_apply] using hD.bdd_mul_uniform (hmf.comp (measurable_const.fun_sub gaussianCoords_measurable)).aestronglyMeasurable ⟨M,fun p=>hB _⟩
  rw [heatConvolution_density hu.ne' hmf,heatConvolution_density hv0.ne' hmf,←integral_sub (hI u hu.ne') (hI v hv0.ne'),
    positiveHeat_density (mul_ne_zero (by norm_num) hv0.ne') hmF,ofReal_norm]
  have hm:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (gaussianProductPDF (2*v) p)*ENNReal.ofReal ‖f (x-gaussianCoords p)‖):=
    (gaussianProductPDF_measurable _).ennreal_ofReal.mul (hmF.comp (measurable_const.sub gaussianCoords_measurable))
  rw [←lintegral_const_mul _ hm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono
  intro p
  dsimp only
  rw [←ofReal_norm,show (gaussianProductPDF u p:ℂ)*f (x-gaussianCoords p)-(gaussianProductPDF v p:ℂ)*f (x-gaussianCoords p)=
    ((gaussianProductPDF u p-gaussianProductPDF v p:ℝ):ℂ)*f (x-gaussianCoords p) by push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _),←mul_assoc]
  apply mul_le_mul_left
  rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num:0≤(6:ℝ)) (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hv)) (by exact_mod_cast hu.le)))]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianProductPDF
  exact actual_gaussianRadialPDF_difference (by exact_mod_cast hu) (by exact_mod_cast hv) (by positivity)
end
end R324

end

/-! ## R324.ActualHeatDoubleFactor -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def doubleHeatCoeff (k:ℕ):ℕ:=if k≤5 then 4*(k+1) else 29-k
def heatDoubleFactor (j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  (4:ℂ)*heatDifference j f x-heatDifference (j+1) f x
def heatSmallPair (k:ℕ)(j:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  heatPairDifference ((k+1:ℕ)/2:ℝ≥0) ((k+2:ℕ)/2:ℝ≥0) j f
lemma actual_doubleHeat_coeff_identity (a:ℕ→ℂ):
    (∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*(a (k+2)-2*a (k+3)+a (k+4)))=
      4*a 2-5*a 8+a 32:=by
  norm_num [Finset.sum_range_succ,doubleHeatCoeff]
  ring
lemma heatConvolution_sub_bounded (t:ℝ≥0){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    heatConvolution t (f-g) x=heatConvolution t f x-heatConvolution t g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  have hIf:Integrable (fun z:Plane=>f (x-z)) (planeGaussian t):=by
    exact (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hBf _)
  have hIg:Integrable (fun z:Plane=>g (x-z)) (planeGaussian t):=by
    exact (integrable_const N).mono' (hmg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hBg _)
  unfold heatConvolution
  simp only [Pi.sub_apply]
  exact integral_sub hIf hIg
lemma actual_heatSmallPair_twice (k:ℕ)(j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatSmallPair 0 j (heatSmallPair k j f) x=
      heatConvolution (((k+2:ℕ)/2:ℝ≥0)*heatScale j) f x-
      2*heatConvolution (((k+3:ℕ)/2:ℝ≥0)*heatScale j) f x+
      heatConvolution (((k+4:ℕ)/2:ℝ≥0)*heatScale j) f x:=by
  unfold heatSmallPair heatPairDifference
  change heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j)
      (heatConvolution (((k+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((k+2:ℕ):ℝ≥0)/2*heatScale j) f) x-
    heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j)
      (heatConvolution (((k+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((k+2:ℕ):ℝ≥0)/2*heatScale j) f) x=_
  rw [heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _),heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _)]
  simp_rw [actual_heat_semigroup _ _ hf.1 hf.2.2.choose_spec.2]
  norm_num
  have e1:(1/2:ℝ≥0)*heatScale j+((k:ℝ≥0)+1)/2*heatScale j=((k:ℝ≥0)+2)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e2:(1/2:ℝ≥0)*heatScale j+((k:ℝ≥0)+2)/2*heatScale j=((k:ℝ≥0)+3)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e3:heatScale j+((k:ℝ≥0)+1)/2*heatScale j=((k:ℝ≥0)+3)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e4:heatScale j+((k:ℝ≥0)+2)/2*heatScale j=((k:ℝ≥0)+4)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  rw [e1,e2,e3,e4]
  ring

theorem actual_heatDoubleFactor_identity (j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatDoubleFactor j f x=∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*heatSmallPair 0 j (heatSmallPair k j f) x:=by
  let a:=fun k:ℕ=>heatConvolution (((k:ℕ)/2:ℝ≥0)*heatScale j) f x
  have he:∀k:ℕ,heatSmallPair 0 j (heatSmallPair k j f) x=a (k+2)-2*a (k+3)+a (k+4):=fun k=>actual_heatSmallPair_twice k j hf x
  simp_rw [he,actual_doubleHeat_coeff_identity]
  unfold a heatDoubleFactor heatDifference
  norm_num
  rw [heatScale_succ_four j,heatScale_succ_four (j+1),heatScale_succ_four j]
  rw [show (4:ℝ≥0)*(4*heatScale j)=16*heatScale j by ring]
  ring
end
end R324

end

/-! ## R324.ActualBoundaryDifferenceGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def boundarySmallPair (j l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  (if l≤j then heatSmallPair 0 j f x else 0)-heatConvolution (heatScale l) (heatSmallPair 0 j f) x
def scaleRatio (k:ℤ):ℝ≥0:=(4:ℝ≥0)^k
lemma heatScale_ratio (j l:ℤ):heatScale j=scaleRatio (j-l)*heatScale l:=by
  unfold heatScale scaleRatio
  have he:(2:ℝ≥0)^j=(2:ℝ≥0)^(j-l)*(2:ℝ≥0)^l:=by rw [←zpow_add₀ (by norm_num:(2:ℝ≥0)≠0)];congr 1;ring
  rw [he,mul_pow]
  congr 1
  calc
    _=((2:ℝ≥0)^(j-l))^((2:ℕ):ℤ):=by rw [zpow_natCast]
    _=(2:ℝ≥0)^((j-l)*2):=by rw [zpow_mul,zpow_natCast];rfl
    _=(2:ℝ≥0)^(2*(j-l)):=by congr 1;ring
    _=((2:ℝ≥0)^(2:ℤ))^(j-l):=by rw [zpow_mul]
    _=_:=by norm_num
lemma boundarySmallPair_expansion (j l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    boundarySmallPair j l f x=
      if l≤j then
        (heatConvolution (heatScale j/2) f x-heatConvolution (heatScale j/2+heatScale l) f x)-
        (heatConvolution (heatScale j) f x-heatConvolution (heatScale j+heatScale l) f x)
      else heatConvolution (heatScale l+heatScale j) f x-heatConvolution (heatScale l+heatScale j/2) f x:=by
  unfold boundarySmallPair heatSmallPair heatPairDifference
  change (if l≤j then heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j) f x-
        heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j) f x else 0)-
      heatConvolution (heatScale l)
        (heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j) f) x=_
  rw [heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _)]
  simp_rw [actual_heat_semigroup _ _ hf.1 hf.2.2.choose_spec.2]
  norm_num
  have h1:(1/2:ℝ≥0)*heatScale j=heatScale j/2:=by apply NNReal.eq;push_cast;ring
  rw [h1]
  split_ifs
  · rw [add_comm (heatScale j/2) (heatScale l),add_comm (heatScale j) (heatScale l)]
    ring
  · ring

def boundaryHeatA (k:ℤ)(j:ℤ):ℝ≥0:=
  if 0≤k then 2*(heatScale j/2+scaleRatio (-k)*heatScale j)
  else 2*(scaleRatio (-k)*heatScale j+heatScale j)
def boundaryHeatB (k:ℤ)(j:ℤ):ℝ≥0:=
  2*(heatScale j+scaleRatio (-k)*heatScale j)
def boundaryGeom (k:ℤ):ℝ≥0∞:=ENNReal.ofReal ((4:ℝ)^(-((Int.natAbs k):ℤ)))
lemma boundaryHeatA_mono (k:ℤ):Monotone (boundaryHeatA k):=by
  intro i j hij
  unfold boundaryHeatA
  split_ifs
  · exact mul_le_mul_right (add_le_add (div_le_div_of_nonneg_right (heatScale_mono hij) (by norm_num)) (mul_le_mul_right (heatScale_mono hij) _)) _
  · exact mul_le_mul_right (add_le_add (mul_le_mul_right (heatScale_mono hij) _) (heatScale_mono hij)) _
lemma boundaryHeatB_mono (k:ℤ):Monotone (boundaryHeatB k):=by
  intro i j hij
  unfold boundaryHeatB
  exact mul_le_mul_right (add_le_add (heatScale_mono hij) (mul_le_mul_right (heatScale_mono hij) _)) _
/-- Actual localized boundary heat kernel pointwise majorant. For fixed
relative integer k=j-l, a positive vector family at monotone times and
geometric payment 4^{-abs k}. This is a genuine physical estimate. -/
theorem actual_boundarySmallPair_majorant (j l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    ENNReal.ofReal ‖boundarySmallPair j l f x‖≤12*boundaryGeom (j-l)*
      (positiveHeat (boundaryHeatA (j-l) j) (fun y=>ENNReal.ofReal ‖f y‖) x+
       positiveHeat (boundaryHeatB (j-l) j) (fun y=>ENNReal.ofReal ‖f y‖) x):=by
  let a:=heatScale j
  let b:=heatScale l
  let k:=j-l
  let F:=fun y=>ENNReal.ofReal ‖f y‖
  have ha:0<a:=heatScale_pos j
  have hb:0<b:=heatScale_pos l
  have hBa:b=scaleRatio (-k)*a:=by unfold a b k;rw [show -(j-l)=l-j by ring];exact heatScale_ratio l j
  have haB:a=scaleRatio k*b:=heatScale_ratio j l
  rw [boundarySmallPair_expansion j l hf]
  by_cases h:l≤j
  · have hk:0≤k:=by unfold k;omega
    rw [if_pos h]
    change ENNReal.ofReal ‖(heatConvolution (a/2) f x-heatConvolution (a/2+b) f x)-
      (heatConvolution a f x-heatConvolution (a+b) f x)‖≤_
    have h1:=actual_heat_variance_difference_majorant (u:=a/2) (v:=a/2+b) (by positivity) le_self_add hf x
    have h2:=actual_heat_variance_difference_majorant (u:=a) (v:=a+b) ha le_self_add hf x
    have hRatio:((b:ℝ)/(a:ℝ))=(4:ℝ)^(-k):=by
      rw [hBa]
      unfold scaleRatio
      push_cast
      exact mul_div_cancel_right₀ _ (ne_of_gt (show 0<(a:ℝ) by exact_mod_cast ha))
    have hG:boundaryGeom k=ENNReal.ofReal ((4:ℝ)^(-k)):=by
      unfold boundaryGeom
      rw [Int.natAbs_of_nonneg hk]
    have he1:6*(((((a/2+b):ℝ≥0):ℝ)-((a/2:ℝ≥0):ℝ))/((a/2:ℝ≥0):ℝ))=12*((4:ℝ)^(-k)):=by
      push_cast
      rw [←hRatio]
      field_simp [ne_of_gt (show 0<(a:ℝ) by exact_mod_cast ha)] <;> ring
    have he2:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))=6*((4:ℝ)^(-k)):=by push_cast;rw [←hRatio];ring
    have hA:boundaryHeatA k j=2*(a/2+b):=by unfold boundaryHeatA;rw [if_pos hk,←hBa]
    have hB:boundaryHeatB k j=2*(a+b):=by unfold boundaryHeatB;rw [←hBa]
    have h1':ENNReal.ofReal ‖heatConvolution (a/2) f x-heatConvolution (a/2+b) f x‖≤12*boundaryGeom k*positiveHeat (boundaryHeatA k j) F x:=by
      unfold F
      rw [hA,hG,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
      convert h1 using 2
      congr 1
      linarith only [he1]
    have h2':ENNReal.ofReal ‖heatConvolution a f x-heatConvolution (a+b) f x‖≤12*boundaryGeom k*positiveHeat (boundaryHeatB k j) F x:=by
      unfold F
      rw [hB,hG,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
      refine h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have hE:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))=6*((4:ℝ)^(-k)):=he2
      have hH:6*(((((a+b):ℝ≥0):ℝ)-(a:ℝ))/(a:ℝ))≤12*((4:ℝ)^(-k)):=by
        rw [hE]
        nlinarith [zpow_pos (by norm_num:0<(4:ℝ)) (-k)]
      simpa [mul_div_assoc] using hH
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add h1' h2').trans_eq (by ring)
  · have hk:k<0:=by unfold k;omega
    rw [if_neg h,norm_sub_rev]
    change ENNReal.ofReal ‖heatConvolution (b+a/2) f x-heatConvolution (b+a) f x‖≤_
    have h1:=actual_heat_variance_difference_majorant (u:=b+a/2) (v:=b+a) (by positivity)
      (add_le_add_right (by apply div_le_self <;> norm_num) _) hf x
    have hG:boundaryGeom k=ENNReal.ofReal ((4:ℝ)^k):=by
      unfold boundaryGeom
      have he:-((Int.natAbs k):ℤ)=k:=by omega
      rw [he]
    have hA:boundaryHeatA k j=2*(b+a):=by unfold boundaryHeatA;rw [if_neg (not_le_of_gt hk),←hBa]
    have hRatio:(a:ℝ)/(b:ℝ)=(4:ℝ)^k:=by
      rw [haB]
      unfold scaleRatio
      push_cast
      exact mul_div_cancel_right₀ _ (ne_of_gt (show 0<(b:ℝ) by exact_mod_cast hb))
    rw [hG,hA,←ENNReal.ofReal_ofNat (n:=12),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))]
    refine h1.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans (mul_le_mul_right le_self_add _))
    have hbR:0<(b:ℝ):=by exact_mod_cast hb
    have haR:0<(a:ℝ):=by exact_mod_cast ha
    push_cast
    rw [←hRatio]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity:0<(b:ℝ)+(a:ℝ)/2)).2
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    apply (le_div_iff₀ hbR).2
    nlinarith only [mul_nonneg hbR.le haR.le,sq_nonneg (a:ℝ)]
end
end R324

end

/-! ## R324.ActualPositiveHeatVectorBase -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
lemma positiveHeat_bound (t:ℝ≥0){F:Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀x,F x≤B)(x:Plane):positiveHeat t F x≤B:=by
  unfold positiveHeat
  exact (lintegral_mono (fun z=>hB _)).trans_eq (by simp)
lemma positiveHeat_square (t:ℝ≥0){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    (positiveHeat t F x)^2≤positiveHeat t (fun y=>F y^2) x:=by
  unfold positiveHeat
  have h:=lintegral_prob_power_le (planeGaussian t) (fun z=>F (x-z)) (hmF.comp (measurable_const.sub measurable_id)) (m:=2) (by norm_num)
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
lemma positiveHeat_pair (t:ℝ≥0){F h:Plane→ℝ≥0∞}(hmF:Measurable F)(hmh:Measurable h):
    (∫⁻x,positiveHeat t F x*h x)=∫⁻x,F x*positiveHeat t h x:=by
  let ν:=planeGaussian t
  let A:Plane×Plane→ℝ≥0∞:=fun p=>F (p.1-p.2)*h p.1
  let B:Plane×Plane→ℝ≥0∞:=fun p=>F p.1*h (p.1+p.2)
  have hmA:Measurable A:=(hmF.comp (measurable_fst.sub measurable_snd)).mul (hmh.comp measurable_fst)
  have hmB:Measurable B:=(hmF.comp measurable_fst).mul (hmh.comp (measurable_fst.add measurable_snd))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveHeat A
      have hMe:Measurable (fun p:Plane=>F (x-p)):=hmF.comp (measurable_const.sub measurable_id)
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) p
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p:Plane=>h (x+p)):=hmh.comp (measurable_const.add measurable_id)
      change (∫⁻p,F x*h (x+p) ∂ν)=F x*positiveHeat t h x
      rw [lintegral_const_mul _ hMe]
      congr 1
      unfold positiveHeat
      conv_lhs=>rw [show ν=Measure.map (fun y:Plane=>-y) ν from (planeGaussian_symmetric t).symm]
      rw [lintegral_map hMe continuous_neg.measurable]
      simp_rw [←sub_eq_add_neg]
      rfl
lemma positiveHeat_mass (t:ℝ≥0){F:Plane→ℝ≥0∞}(hm:Measurable F):
    (∫⁻x,positiveHeat t F x)=∫⁻x,F x:=by
  have h:=positiveHeat_pair t hm (h:=fun _=>1) measurable_const
  simpa [positiveHeat] using h
lemma positiveHeat_real_eq (t:ℝ≥0){h:Plane→ℝ}(hm:Measurable h)(h0:∀x,0≤h x){M:ℝ}(hM:∀x,h x≤M)(x:Plane):
    positiveHeat t (fun y=>ENNReal.ofReal (h y)) x=ENNReal.ofReal (heatReal t h x):=by
  have hI:Integrable (fun z:Plane=>h (x-z)) (planeGaussian t):=by
    apply (integrable_const M).mono' (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact Eventually.of_forall fun z=>by change ‖h (x-z)‖≤M;rw [Real.norm_of_nonneg (h0 _)];exact hM _
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>h0 _)).symm

def positiveHeatMax {N:ℕ}(t:Time N→ℝ≥0)(h:Plane→ℝ)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)
lemma positiveHeatMax_measurable {N:ℕ}(t:Time N→ℝ≥0){h:Plane→ℝ}(hm:Measurable h):Measurable (positiveHeatMax t h):=by
  unfold positiveHeatMax
  have hS:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Plane=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact (positiveHeat_measurable (t i) hm.ennreal_ofReal).max ih
  exact hS _
lemma actual_positiveHeatMax_Lp {N:ℕ}(t:Time N→ℝ≥0)(ht:Monotone t)
    {h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h)(h0:∀x,0≤h x){M p:ℝ}(hM:∀x,h x≤M)(hp:1<p):
    (∫⁻x,(positiveHeatMax t h x)^p)≤heatMaxLpC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  have hh:=actual_heatReal_monotone_max_Lp t ht hm hi (fun x=>by rw [abs_of_nonneg (h0 x)];exact hM x) hp
  have he:∀x,(positiveHeatMax t h x)^p≤finiteMaxPower (fun i=>heatReal (t i) h x) p:=by
    intro x
    unfold positiveHeatMax finiteMaxPower
    have hne:(Finset.univ:Finset (Time N)).Nonempty:=Finset.univ_nonempty
    obtain ⟨i,hi,hI⟩:=Finset.exists_mem_eq_sup' hne (fun i=>positiveHeat (t i) (fun y=>ENNReal.ofReal (h y)) x)
    rw [←Finset.sup'_eq_sup hne,hI,positiveHeat_real_eq _ hm h0 hM]
    have hN:0≤heatReal (t i) h x:=integral_nonneg (fun y=>h0 _)
    rw [ENNReal.ofReal_rpow_of_nonneg hN (by linarith)]
    rw [←Real.norm_of_nonneg hN]
    exact Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖heatReal (t i) h x‖^p)) hi
  refine (lintegral_mono he).trans (hh.trans_eq ?_)
  congr 1
  apply lintegral_congr
  intro x
  rw [abs_of_nonneg (h0 x)]
end
end R324

end

/-! ## R324.ActualPositiveHeatVectorLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
def positiveHeatVectorC (p:ℝ):ℝ≥0∞:=
  if 2<p then (heatMaxLpC ((p/2)/(p/2-1)))^((p/2-1))
  else if p<2 then (heatMaxLpC ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))
  else 1
lemma actual_positive_heat_full_payment (t:Time N→ℝ≥0)(f:Time N→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i))
    {h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorPosSq (fun i=>positiveHeat (t i) (f i)) x*ENNReal.ofReal (h x))≤
      ∫⁻x,vectorPosSq f x*positiveHeatMax t h x:=by
  let H:=fun x=>ENNReal.ofReal (h x)
  let T:=fun i=>positiveHeat (t i) (f i)
  have hmH:=hm.ennreal_ofReal
  have hmA:=positiveHeatMax_measurable t hm
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  have hPay:∀i,(∫⁻x,(T i x)^2*H x)≤∫⁻x,(f i x)^2*positiveHeatMax t h x:=by
    intro i
    refine (lintegral_mono (fun x=>mul_le_mul_left (positiveHeat_square (t i) (hf i) x) _)).trans ?_
    rw [positiveHeat_pair _ ((hf i).pow_const (2:ℕ)) hmH]
    exact lintegral_mono fun x=>mul_le_mul_right (Finset.le_sup (f:=fun i=>positiveHeat (t i) H x) (Finset.mem_univ i)) _
  unfold vectorPosSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ (fun i _=>((hmT i).pow_const (2:ℕ)).fun_mul hmH),
    lintegral_finsetSum _ (fun i _=>((hf i).pow_const (2:ℕ)).fun_mul hmA)]
  exact Finset.sum_le_sum (fun i _=>hPay i)

theorem actual_positive_heat_vector_above_two (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){q:ℝ}(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^q)≤
      (heatMaxLpC (q/(q-1)))^(q-1)*(∫⁻x,(vectorPosSq f x)^q):=by
  let s:=q/(q-1)
  let C:ℝ≥0∞:=(heatMaxLpC s)^(1/s)
  let G:=vectorPosSq f
  let T:=fun i=>positiveHeat (t i) (f i)
  let F:=vectorPosSq T
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  have hmF:=vectorPosSq_measurable hmT
  have hmG:=vectorPosSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card (Time N):ℝ≥0∞)*M^2
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hMt)
  have hFb:∀x,F x≤B:=fun x=>vectorPosSq_le_bound (fun i x=>positiveHeat_bound (t i) (hM i) x) x
  have hTest:∀h:Plane→ℝ,Measurable h→Integrable h volume→(∀x,0≤h x)→(∃M:ℝ,∀x,h x≤M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi h0 hBound
    obtain ⟨H,hH⟩:=hBound
    have hPay:=actual_positive_heat_full_payment t f hf hm
    refine hPay.trans ?_
    let A:=positiveHeatMax t h
    have hmA:=positiveHeatMax_measurable t hm
    have hHold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_positiveHeatMax_Lp t ht hm hi h0 hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(heatMaxLpC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=ENNReal.rpow_le_rpow hA (by positivity)
    refine (hHold.trans (mul_le_mul_right hA' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D C
    ring
  have hh:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hh.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/q*q=1 by field_simp [ne_of_gt (by linarith:0<q)],ENNReal.rpow_one]
  congr 2
  unfold s
  field_simp [ne_of_gt (by linarith:0<q),ne_of_gt (by linarith:0<q-1)] <;> ring
theorem actual_positive_heat_vector_below_two (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){p:ℝ}(hp:1<p)(hp2:p<2):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^(p/2))≤
      (heatMaxLpC ((p/(p-1)/2)/(p/(p-1)/2-1)))^((p/(p-1)/2-1)*(p-1))*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  let s:=p/(p-1)
  have hs:2<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let q:=s/2
  have hq:1<q:=by unfold q;linarith
  let C:ℝ≥0∞:=(heatMaxLpC (q/(q-1)))^(q-1)
  let T:=fun i=>positiveHeat (t i) (f i)
  have hmT:∀i,Measurable (T i):=fun i=>positiveHeat_measurable _ (hf i)
  let D:=C^(1/s)*(∫⁻x,(vectorPosSq f x)^(p/2))^(1/p)
  have hTest:∀g:Time N→Plane→ℝ≥0∞,(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤A)→
      (∫⁻x,∑i,T i x*g i x)≤D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s):=by
    intro g hg hBg
    obtain ⟨A,hA,hBA⟩:=hBg
    let B:=fun i=>positiveHeat (t i) (g i)
    have hmB:∀i,Measurable (B i):=fun i=>positiveHeat_measurable _ (hg i)
    have hSwap:(∫⁻x,∑i,T i x*g i x)=∫⁻x,∑i,f i x*B i x:=by
      rw [lintegral_finsetSum _ (fun i _=>(hmT i).fun_mul (hg i)),lintegral_finsetSum _ (fun i _=>(hf i).fun_mul (hmB i))]
      exact Finset.sum_congr rfl (fun i _=>positiveHeat_pair _ (hf i) (hg i))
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
    have hB:=actual_positive_heat_vector_above_two t ht g hg hBA hA hq
    have hB':(∫⁻x,(vectorPosSq B x)^(s/2))^(1/s)≤(C*(∫⁻x,(vectorPosSq g x)^(s/2)))^(1/s):=
      ENNReal.rpow_le_rpow hB (by positivity)
    refine (hh.trans (mul_le_mul_right hB' _)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold D
    ring
  have h:=actual_positive_vector_dual hmT hMt (fun i x=>positiveHeat_bound (t i) (hM i) x) hp D hTest
  refine h.trans_eq ?_
  unfold D C
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  simp_rw [←ENNReal.rpow_mul]
  rw [show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  congr 2
  unfold q s
  have h0:p≠0:=by linarith
  have h1:p-1≠0:=by linarith
  field_simp [h0,h1] <;> ring

theorem actual_positive_heat_vector_all_p (t:Time N→ℝ≥0)(ht:Monotone t)(f:Time N→Plane→ℝ≥0∞)
    (hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x≤M)(hMt:M≠⊤){p:ℝ}(hp:1<p):
    (∫⁻x,(vectorPosSq (fun i=>positiveHeat (t i) (f i)) x)^(p/2))≤
      positiveHeatVectorC p*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  unfold positiveHeatVectorC
  split_ifs with h h'
  · exact actual_positive_heat_vector_above_two t ht f hf hM hMt (by linarith)
  · exact actual_positive_heat_vector_below_two t ht f hf hM hMt hp h'
  · have he:p=2:=by linarith
    subst p
    norm_num
    unfold vectorPosSq
    rw [lintegral_finsetSum _ (fun i _=>(positiveHeat_measurable _ (hf i)).pow_const (2:ℕ)),
      lintegral_finsetSum _ (fun i _=>(hf i).pow_const (2:ℕ))]
    apply Finset.sum_le_sum
    intro i hi
    exact (lintegral_mono (positiveHeat_square (t i) (hf i))).trans_eq (positiveHeat_mass (t i) ((hf i).pow_const (2:ℕ)))
end
end R324

end

/-! ## R324.ActualBoundarySmallVectorLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
def boundarySmallVectorC (p:ℝ):ℝ≥0∞:=2*4^(p/2)*2^(p/2)*12^p*positiveHeatVectorC p
theorem actual_boundarySmallPair_vector_Lp (l:Time N→ℤ)(hl:Monotone l)(k:ℤ)
    (f:Time N→Plane→ℂ)(hf:∀i,BoundedData volume (f i)){M p:ℝ}(hM:∀i x,‖f i x‖≤M)(hp:1<p):
    (∫⁻x,(vectorSq (fun i=>boundarySmallPair (l i+k) (l i) (f i)) x)^(p/2))≤
      boundarySmallVectorC p*(boundaryGeom k)^p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let j:=fun i:Time N=>l i+k
  let A:=fun i=>boundaryHeatA k (j i)
  let B:=fun i=>boundaryHeatB k (j i)
  have hj:Monotone j:=fun i i' hi=>add_le_add_left (hl hi) _
  have hA:Monotone A:=(boundaryHeatA_mono k).comp hj
  have hB:Monotone B:=(boundaryHeatB_mono k).comp hj
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hmg:∀i,Measurable (g i):=fun i=>(hf i).1.norm.ennreal_ofReal
  let G:=fun i=>positiveHeat (A i) (g i)
  let H:=fun i=>positiveHeat (B i) (g i)
  have hmG:∀i,Measurable (G i):=fun i=>positiveHeat_measurable _ (hmg i)
  have hmH:∀i,Measurable (H i):=fun i=>positiveHeat_measurable _ (hmg i)
  let c:=12*boundaryGeom k
  have hc:∀i x,ENNReal.ofReal ‖boundarySmallPair (j i) (l i) (f i) x‖≤c*(G i x+H i x):=by
    intro i x
    have h:=actual_boundarySmallPair_majorant (j i) (l i) (hf i) x
    have e:j i-l i=k:=by unfold j;ring
    rw [e] at h
    exact h
  have hSq:∀x,vectorSq (fun i=>boundarySmallPair (j i) (l i) (f i)) x≤
      (4*c^2)*(vectorPosSq G x+vectorPosSq H x):=by
    intro x
    unfold vectorSq vectorPosSq
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    refine (pow_le_pow_left' (hc i x) 2).trans ?_
    rw [mul_pow]
    have h1:(G i x+H i x)^2≤4*((G i x)^2+(H i x)^2):=by
      have hh:=ennreal_rpow_add_coarse (G i x) (H i x) (show 0≤(2:ℝ) by norm_num)
      simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using (show (G i x+H i x)^((2:ℝ))≤4*((G i x)^((2:ℝ))+(H i x)^((2:ℝ))) by simpa only [show (2:ℝ≥0∞)^(2:ℝ)=4 by rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast];norm_num] using hh)
    exact (mul_le_mul_right h1 _).trans_eq (by ring)
  have hPt:∀x,(vectorSq (fun i=>boundarySmallPair (j i) (l i) (f i)) x)^(p/2)≤
      (4*c^2)^(p/2)*2^(p/2)*((vectorPosSq G x)^(p/2)+(vectorPosSq H x)^(p/2)):=by
    intro x
    refine (ENNReal.rpow_le_rpow (hSq x) (by positivity:p/2≥0)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact (mul_le_mul_right (ennreal_rpow_add_coarse _ _ (by positivity:p/2≥0)) _).trans_eq (by ring)
  have hGA:=actual_positive_heat_vector_all_p A hA g hmg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  have hHA:=actual_positive_heat_vector_all_p B hB g hmg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  have he:∀x,vectorPosSq g x=vectorSq f x:=by
    intro x
    unfold vectorPosSq vectorSq g
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he] at hGA hHA
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((vectorPosSq_measurable hmG).pow_const _ |>.fun_add ((vectorPosSq_measurable hmH).pow_const _)),
    lintegral_add_left ((vectorPosSq_measurable hmG).pow_const _)]
  refine (mul_le_mul_right (add_le_add hGA hHA) _).trans_eq ?_
  unfold boundarySmallVectorC c
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:p/2≥0),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
    show (2:ℕ)*(p/2)=p by push_cast;ring,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  ring
end
end R324

end

/-! ## R324.ActualDoubleFactorTotalLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def doubleLocalizedAnnulus (K:Circle→ℂ)(j h:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  actualAnnulusAt K ((2:ℝ)^j) (heatDoubleFactor (j-h) f)
def doubleLocalizedTotal (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,doubleLocalizedAnnulus K j h f x
def doubleTotalSingle (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(k:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)) x
lemma actual_annulus_input_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){I:Type*}(T:Finset I)(g:I→Plane→ℂ)(hg:∀i,BoundedData volume (g i))(x:Plane):
    actualAnnulusAt K R (fun y=>∑i∈T,g i y) x=∑i∈T,actualAnnulusAt K R (g i) x:=by
  unfold actualAnnulusAt shiftConvolution
  simp_rw [Finset.mul_sum]
  apply integral_finsetSum
  intro i hi
  obtain ⟨hm,hin,M,hM,hB⟩:=hg i
  have hW:=annulusWeight_integrable hmK hK
  simpa only [mul_comm,Function.comp_apply] using hW.bdd_mul_uniform (hm.comp (measurable_const.fun_sub (annulusShift_measurable R))).aestronglyMeasurable ⟨M,fun z=>hB _⟩
lemma BoundedData.const_mul_plane {f:Plane→ℂ}(hf:BoundedData volume f)(c:ℂ):BoundedData volume (fun x=>c*f x):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨measurable_const.mul hm,hi.const_mul c,‖c‖*M,by positivity,fun x=>?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
lemma actual_annulus_input_const_mul (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(c:ℂ)(x:Plane):
    actualAnnulusAt K R (fun y=>c*f y) x=c*actualAnnulusAt K R f x:=by
  unfold actualAnnulusAt shiftConvolution
  simp_rw [show ∀a b:ℂ,a*(c*b)=c*(a*b) by intro a b;ring,integral_const_mul]
lemma BoundedData.heatSmallPair {f:Plane→ℂ}(hf:BoundedData volume f)(k:ℕ)(j:ℤ):
    BoundedData volume (heatSmallPair k j f):=hf.heatPair _ _ _
lemma actual_doubleLocalizedTotal_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedTotal K S h f x=∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*doubleTotalSingle K S h k f x:=by
  unfold doubleLocalizedTotal doubleLocalizedAnnulus doubleTotalSingle
  simp_rw [show ∀j:ℤ,heatDoubleFactor (j-h) f=(fun y=>∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f) y)
      from fun j=>funext (actual_heatDoubleFactor_identity (j-h) hf)]
  have hB:∀j:ℤ,∀k:ℕ,BoundedData volume (fun y=>(doubleHeatCoeff k:ℂ)*heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f) y):=
    fun j k=>((hf.heatSmallPair k (j-h)).heatSmallPair 0 (j-h)).const_mul_plane _
  have hComm:∀j:ℤ,∀k:ℕ,actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair 0 (j-h) (heatSmallPair k (j-h) f)) x=
      heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)) x:=
    fun j k=>(heatPair_annulus_commute hmK hK _ _ _ _ (hf.heatSmallPair k _) x).symm
  simp_rw [actual_annulus_input_sum hmK hK _ _ _ (hB _),actual_annulus_input_const_mul,hComm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]

theorem actual_doubleTotalSingle_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ)(k:ℕ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖doubleTotalSingle K S h k f x‖^p))≤
      (heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p*
        (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let g:=fun j:ℤ=>actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair k (j-h) f)
  let T:=S.image (fun j=>j-h)
  let G:=fun l:ℤ=>g (l+h)
  have hg:∀j,BoundedData volume (g j):=fun j=>(hf.heatSmallPair k _).annulus hmK hK _
  have hS:=actual_heatPair_synthesis_Lp ((1:ℕ)/2:ℝ≥0) ((2:ℕ)/2:ℝ≥0)
    (by apply NNReal.coe_le_coe.mp; norm_num) (by apply NNReal.coe_le_coe.mp; norm_num) T G (fun l=>hg (l+h)) hp -- inequalities fixed below
  have hT:∀F:ℤ→ℝ≥0∞,(∑l∈T,F (l+h))=∑j∈S,F j:=by
    intro F
    unfold T
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    apply Finset.sum_congr rfl (fun j _=>by rw [sub_add_cancel])
  have hEq:∀x,doubleTotalSingle K S h k f x=∑l∈T,heatPairDifference ((1:ℕ)/2:ℝ≥0) ((2:ℕ)/2:ℝ≥0) l (G l) x:=by
    intro x
    unfold doubleTotalSingle T G g heatSmallPair
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    simp only [sub_add_cancel]
  simp_rw [←hEq,show ∀x,(∑l∈T,ENNReal.ofReal (‖G l x‖^2))=∑j∈S,ENNReal.ofReal (‖g j x‖^2) from fun x=>hT (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))] at hS
  refine hS.trans ?_
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let a:=fun j:↥S=>heatSmallPair k (j.val-h) f
  have hmg:∀j:↥S,Measurable (a j):=fun j=>(show BoundedData volume f from ⟨hmf,hif,M,hM,hB⟩).heatSmallPair k _ |>.1
  have ha:∀j:↥S,∀x,‖a j x‖≤2*M:=fun j x=>(norm_sub_le _ _).trans (by
    have h1:=heatConvolution_bound (((k+1:ℕ)/2:ℝ≥0)*heatScale (j.val-h)) hmf hB x
    have h2:=heatConvolution_bound (((k+2:ℕ)/2:ℝ≥0)*heatScale (j.val-h)) hmf hB x
    linarith)
  have hV:=actual_annular_vector_Lp hmK hK (fun j:↥S=>(2:ℝ)^j.val) (fun j=>by positivity) a hmg ha hp
  have he1:∀x,vectorSq (fun j:↥S=>actualAnnulusAt K ((2:ℝ)^j.val) (a j)) x=∑j∈S,ENNReal.ofReal (‖g j x‖^2):=
    fun x=>Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖g j x‖^2))
  have he2:∀x,vectorSq a x=∑l∈T,ENNReal.ofReal (‖heatSmallPair k l f x‖^2):=by
    intro x
    unfold vectorSq a T
    rw [Finset.sum_image (fun i _ j _ hij=>sub_left_injective hij)]
    exact Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖heatSmallPair k (j-h) f x‖^2))
  simp_rw [he1,he2] at hV
  have hU:((k+1:ℕ)/2:ℝ≥0)≤((k+2:ℕ)/2:ℝ≥0):=by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show k+1≤k+2 by omega)) (by norm_num)
  have hUV:((k+2:ℕ)/2:ℝ≥0)≤4*((k+1:ℕ)/2:ℝ≥0):=by
    apply NNReal.coe_le_coe.mp
    push_cast
    have hk:0≤(k:ℝ):=by positivity
    linarith
  have hQ:=actual_heatPairDifference_square_Lp _ _ hU hUV T hmf hif hB hp
  have hB':(∫⁻x,(∑j∈S,ENNReal.ofReal (‖g j x‖^2))^(p/2))≤positiveAnnularVectorC K p*heatSqC p*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p)):=hV.trans ((mul_le_mul_right hQ _).trans_eq (by unfold heatSqC;ring))
  exact (mul_le_mul_right hB' _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualDoubleTotalUniformLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def doubleTotalNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (∑k∈Finset.range 29,(doubleHeatCoeff k:ℝ≥0∞))*
    ((heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p)^(1/p)
lemma doubleTotalSingle_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ)(k:ℕ){f:Plane→ℂ}(hf:BoundedData volume f):
    BoundedData volume (doubleTotalSingle K S h k f):=
  BoundedData.sum_plane S _ (fun j=>(((hf.heatSmallPair k (j-h)).annulus hmK hK ((2:ℝ)^j)).heatSmallPair 0 (j-h)))
theorem actual_doubleTotal_uniform_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖doubleLocalizedTotal K S h f x‖^p))≤
      (doubleTotalNormC K p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let C:=((heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p)^(1/p)
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  let F:=fun k x=>ENNReal.ofReal ‖doubleTotalSingle K S h k f x‖
  let G:=fun k x=>(doubleHeatCoeff k:ℝ≥0∞)*F k x
  have hmF:∀k,Measurable (F k):=fun k=>(doubleTotalSingle_boundedData hmK hK S h k hf).1.norm.ennreal_ofReal
  have hmG:∀k,Measurable (G k):=fun k=>measurable_const.mul (hmF k)
  have hPt:∀x,ENNReal.ofReal ‖doubleLocalizedTotal K S h f x‖≤∑k∈Finset.range 29,G k x:=by
    intro x
    rw [actual_doubleLocalizedTotal_eq hmK hK S h hf]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq ?_
    simp_rw [norm_mul,ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    apply Finset.sum_congr rfl
    intro k hk
    unfold G F
    norm_num
  have hSum:positiveMoment volume p (fun x=>ENNReal.ofReal ‖doubleLocalizedTotal K S h f x‖)≤
      ∑k∈Finset.range 29,positiveMoment volume p (G k):=
    (positiveMoment_mono volume (by linarith) hPt).trans (positiveMoment_finset_sum volume (by linarith) _ G hmG)
  have hB:∀k,positiveMoment volume p (G k)≤(doubleHeatCoeff k:ℝ≥0∞)*C*J:=by
    intro k
    unfold G
    rw [positiveMoment_mul_const volume (by linarith:0<p) _ (hmF k),min_eq_left hp.le,ENNReal.rpow_one]
    have hh:=actual_doubleTotalSingle_Lp hmK hK S h k hf hp
    have hP:=ENNReal.rpow_le_rpow hh (by positivity:0≤1/p)
    unfold positiveMoment F
    rw [if_pos hp.le]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)]
    refine (mul_le_mul_right hP _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold C J
    ring
  have hNorm:=hSum.trans (Finset.sum_le_sum (fun k _=>hB k))
  rw [←Finset.sum_mul,←Finset.sum_mul] at hNorm
  unfold positiveMoment at hNorm
  rw [if_pos hp.le] at hNorm
  have hp' :=ENNReal.rpow_le_rpow hNorm (by linarith:0≤p)
  rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hp'
  unfold J at hp'
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
    show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hp'
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)] at hp'
  exact hp'
end
end R324

end

/-! ## R324.ActualComplexVectorMinkowski -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {I:Type*}[Fintype I]
def vectorNorm (f:I→Plane→ℂ)(x:Plane):ℝ≥0∞:=(vectorSq f x)^(1/2:ℝ)
lemma vectorNorm_measurable {f:I→Plane→ℂ}(hf:∀i,Measurable (f i)):Measurable (vectorNorm f):=
  (Finset.measurable_sum _ (fun i _=>((hf i).norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
lemma vectorNorm_eq_real (f:I→Plane→ℂ)(x:Plane):vectorNorm f x=ENNReal.ofReal (Real.sqrt (∑i,‖f i x‖^2)):=by
  unfold vectorNorm vectorSq
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
lemma vectorNorm_finset_triangle {J:Type*}(S:Finset J)(f:J→I→Plane→ℂ)(x:Plane):
    vectorNorm (fun i y=>∑j∈S,f j i y) x≤∑j∈S,vectorNorm (f j) x:=by
  simp_rw [vectorNorm_eq_real]
  have hPt:∀i:I,‖∑j∈S,f j i x‖≤∑j∈S,‖f j i x‖:=fun i=>norm_sum_le _ _
  have h1:Real.sqrt (∑i:I,‖∑j∈S,f j i x‖^2)≤Real.sqrt (∑i:I,(∑j∈S,‖f j i x‖)^2):=
    Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hPt i) 2))
  have h2:=finite_l2_triangle (J:=I) S (fun j i=>‖f j i x‖)
  exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun j _=>Real.sqrt_nonneg _))
lemma vectorNorm_smul (f:I→Plane→ℂ)(c:ℂ)(x:Plane):
    vectorNorm (fun i y=>c*f i y) x=ENNReal.ofReal ‖c‖*vectorNorm f x:=by
  unfold vectorNorm vectorSq
  simp_rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  rw [←Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_pow (norm_nonneg _),
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num
def vectorLpNorm (p:ℝ)(f:I→Plane→ℂ):ℝ≥0∞:=(∫⁻x,(vectorSq f x)^(p/2))^(1/p)
lemma vectorLpNorm_eq_positiveMoment {p:ℝ}(hp:1≤p)(f:I→Plane→ℂ):
    vectorLpNorm p f=positiveMoment volume p (vectorNorm f):=by
  unfold vectorLpNorm positiveMoment vectorNorm
  rw [if_pos hp]
  simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
theorem vectorLpNorm_finset_triangle {p:ℝ}(hp:1≤p){J:Type*}(S:Finset J)(f:J→I→Plane→ℂ)
    (hf:∀j i,Measurable (f j i)):
    vectorLpNorm p (fun i y=>∑j∈S,f j i y)≤∑j∈S,vectorLpNorm p (f j):=by
  simp_rw [vectorLpNorm_eq_positiveMoment hp]
  exact (positiveMoment_mono volume (by linarith:0<p) (vectorNorm_finset_triangle S f)).trans
    (positiveMoment_finset_sum volume (by linarith:0<p) S _ (fun j=>vectorNorm_measurable (hf j)))
lemma vectorLpNorm_smul {p:ℝ}(hp:1≤p)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i))(c:ℂ):
    vectorLpNorm p (fun i y=>c*f i y)=ENNReal.ofReal ‖c‖*vectorLpNorm p f:=by
  simp_rw [vectorLpNorm_eq_positiveMoment hp]
  rw [show vectorNorm (fun i y=>c*f i y)=(fun x=>ENNReal.ofReal ‖c‖*vectorNorm f x) from funext (vectorNorm_smul f c)]
  rw [positiveMoment_mul_const volume (by linarith:0<p) _ (vectorNorm_measurable hf),min_eq_left hp,ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualBoundaryComponentLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma BoundedData.zero_plane:BoundedData volume (fun _:Plane=>(0:ℂ)):=⟨measurable_const,integrable_zero _ _ _,0,le_rfl,by simp⟩
def boundaryInput (K:Circle→ℂ)(S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ)(f:Plane→ℂ)(i:Time N):Plane→ℂ:=
  if l i+k∈S then actualAnnulusAt K ((2:ℝ)^(l i+k)) (heatSmallPair c (l i+k-h) f) else fun _=>0
def boundaryComponent (K:Circle→ℂ)(S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ)(f:Plane→ℂ)(i:Time N):Plane→ℂ:=
  boundarySmallPair (l i+k-h) (l i-h) (boundaryInput K S l h k c f i)
lemma BoundedData.boundarySmallPair {f:Plane→ℂ}(hf:BoundedData volume f)(j l:ℤ):
    BoundedData volume (boundarySmallPair j l f):=by
  unfold R324.boundarySmallPair
  by_cases hl:l≤j
  · simp only [hl,if_true]
    exact (hf.heatSmallPair 0 j).sub_plane ((hf.heatSmallPair 0 j).heat (heatScale l))
  · simp only [hl,if_false]
    exact BoundedData.zero_plane.sub_plane ((hf.heatSmallPair 0 j).heat (heatScale l))
lemma boundaryInput_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N):
    BoundedData volume (boundaryInput K S l h k c f i):=by
  unfold boundaryInput
  split_ifs
  · exact (hf.heatSmallPair c _).annulus hmK hK _
  · exact BoundedData.zero_plane
lemma boundaryComponent_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N):
    BoundedData volume (boundaryComponent K S l h k c f i):=
  (boundaryInput_boundedData hmK hK S l h k c hf i).boundarySmallPair _ _
def boundaryComponentNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (boundarySmallVectorC p)^(1/p)*(positiveAnnularVectorC K p*heatSqC p)^(1/p)

theorem actual_boundaryComponent_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h k:ℤ)(c:ℕ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    vectorLpNorm p (boundaryComponent K S l h k c f)≤
      boundaryComponentNormC K p*boundaryGeom k*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let a:=fun i:Time N=>if l i+k∈S then heatSmallPair c (l i+k-h) f else fun _=>0
  let g:=boundaryInput K S l h k c f
  have hg:∀i,BoundedData volume (g i):=fun i=>boundaryInput_boundedData hmK hK S l h k c hf i
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hBa:∀i x,‖a i x‖≤2*M:=by
    intro i x
    unfold a
    split_ifs
    · exact (norm_sub_le _ _).trans (by
        have h1:=heatConvolution_bound (((c+1:ℕ)/2:ℝ≥0)*heatScale (l i+k-h)) hmf hB x
        have h2:=heatConvolution_bound (((c+2:ℕ)/2:ℝ≥0)*heatScale (l i+k-h)) hmf hB x
        linarith)
    · simp;positivity
  have hma:∀i,Measurable (a i):=by
    intro i
    unfold a
    split_ifs
    · exact (show BoundedData volume f from ⟨hmf,hif,M,hM,hB⟩).heatSmallPair _ _ |>.1
    · exact measurable_const
  have he:∀i,actualAnnulusAt K ((2:ℝ)^(l i+k)) (a i)=g i:=by
    intro i
    unfold a g boundaryInput
    split_ifs
    · rfl
    · funext x; simp [actualAnnulusAt,shiftConvolution]
  have hBg:∀i x,‖g i x‖≤2*M*(∫z,‖annulusWeight K z‖ ∂annulusParamMeasure):=by
    intro i x
    rw [←he]
    exact shiftConvolution_bound _ _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) (hma i) (hBa i) x
  have hV:=actual_annular_vector_Lp hmK hK (fun i:Time N=>(2:ℝ)^(l i+k)) (fun i=>by positivity) a hma hBa hp
  simp_rw [he] at hV
  let T:=S.image (fun j=>j-h)
  have hSq:∀x,vectorSq a x≤∑j∈T,ENNReal.ofReal (‖heatSmallPair c j f x‖^2):=by
    intro x
    let U:=Finset.univ.filter (fun i:Time N=>l i+k∈S)
    let F:=fun j:ℤ=>ENNReal.ofReal (‖heatSmallPair c j f x‖^2)
    have hEq:vectorSq a x=∑i∈U,F (l i+k-h):=by
      unfold vectorSq U
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      unfold a F
      split_ifs <;> simp
    rw [hEq,←Finset.sum_image (f:=F) (fun i _ j _ hej=>hl.injective (by omega : l i=l j))]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>bot_le)
    intro z hz
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨l i+k,(Finset.mem_filter.mp hi).2,rfl⟩
  have hU:((c+1:ℕ)/2:ℝ≥0)≤((c+2:ℕ)/2:ℝ≥0):=by
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show c+1≤c+2 by omega)) (by norm_num)
  have hUV:((c+2:ℕ)/2:ℝ≥0)≤4*((c+1:ℕ)/2:ℝ≥0):=by
    apply NNReal.coe_le_coe.mp
    push_cast
    have hC:0≤(c:ℝ):=by positivity
    linarith
  have hQ:=actual_heatPairDifference_square_Lp _ _ hU hUV T hmf hif hB hp
  have hIn:(∫⁻x,(vectorSq g x)^(p/2))≤positiveAnnularVectorC K p*heatSqC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    refine hV.trans ?_
    have hh:=(lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSq x) (by positivity:p/2≥0))).trans hQ
    exact (mul_le_mul_right hh _).trans_eq (by unfold heatSqC;ring)
  let b:=fun i:Time N=>l i-h
  have hb:Monotone b:=fun i j hij=>sub_le_sub_right (hl.monotone hij) h
  have hP:=actual_boundarySmallPair_vector_Lp b hb k g hg hBg hp
  have hbEq:∀i x,boundarySmallPair (b i+k) (b i) (g i) x=boundaryComponent K S l h k c f i x:=by
    intro i x
    unfold b g boundaryComponent
    rw [show l i-h+k=l i+k-h by ring]
  have heQ:(fun i=>boundarySmallPair (b i+k) (b i) (g i))=boundaryComponent K S l h k c f:=funext (fun i=>funext (hbEq i))
  rw [heQ] at hP
  have hFull:=hP.trans (mul_le_mul_right hIn _)
  unfold vectorLpNorm boundaryComponentNormC
  refine (ENNReal.rpow_le_rpow hFull (by positivity:0≤1/p)).trans_eq ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p)]
  rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  ring
end
end R324

end

/-! ## R324.ActualBoundarySumLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3700000
variable {N:ℕ}
def doubleLocalizedTail (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  doubleLocalizedTotal K (S.filter (fun j=>l≤j)) h f
def doubleLocalizedBoundary (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  doubleLocalizedTail K S h l f x-heatConvolution (heatScale (l-h)) (doubleLocalizedTotal K S h f) x
def boundaryOffsets (S:Finset ℤ)(l:Time N→ℤ):Finset ℤ:=
  (S.product (Finset.univ:Finset (Time N))).image (fun p=>p.1-l p.2)
lemma boundarySmallPair_zero (j l:ℤ)(x:Plane):boundarySmallPair j l (fun _=>0) x=0:=by
  unfold boundarySmallPair heatSmallPair heatPairDifference heatConvolution
  simp
lemma heatConvolution_finset_sum (t:ℝ≥0){I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i,BoundedData volume (f i))(x:Plane):
    heatConvolution t (fun y=>∑i∈S,f i y) x=∑i∈S,heatConvolution t (f i) x:=by
  unfold heatConvolution
  apply integral_finsetSum
  intro i hi
  obtain ⟨hm,hin,M,hM,hB⟩:=hf i
  apply (integrable_const M).mono' (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun y=>hB _
lemma heatConvolution_const_mul (t:ℝ≥0)(c:ℂ)(f:Plane→ℂ)(x:Plane):
    heatConvolution t (fun y=>c*f y) x=c*heatConvolution t f x:=by unfold heatConvolution;rw [integral_const_mul]
lemma doubleLocalizedAnnulus_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (j h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedAnnulus K j h f):=
  (((hf.heatDifference _).const_mul_plane (4:ℂ)).sub_plane (hf.heatDifference _)).annulus hmK hK _
lemma doubleLocalizedTotal_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedTotal K S h f):=
  BoundedData.sum_plane _ _ fun j=>doubleLocalizedAnnulus_boundedData hmK hK j h hf
lemma doubleLocalizedBoundary_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (doubleLocalizedBoundary K S h l f):=
  (doubleLocalizedTotal_boundedData hmK hK _ _ hf).sub_plane ((doubleLocalizedTotal_boundedData hmK hK _ _ hf).heat _)
lemma singleDoubleLocalizedAnnulus_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedAnnulus K j h f x=∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*
      heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
  simpa [doubleLocalizedTotal,doubleTotalSingle] using actual_doubleLocalizedTotal_eq hmK hK {j} h hf x

theorem actual_doubleLocalizedBoundary_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(i:Time N)(x:Plane):
    doubleLocalizedBoundary K S h (l i) f x=
      ∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*∑k∈boundaryOffsets S l,boundaryComponent K S l h k c f i x:=by
  unfold doubleLocalizedBoundary doubleLocalizedTail doubleLocalizedTotal
  rw [heatConvolution_finset_sum _ S _ (fun j=>doubleLocalizedAnnulus_boundedData hmK hK j h hf)]
  rw [Finset.sum_filter,←Finset.sum_sub_distrib]
  have he:∀j:ℤ,(if l i≤j then doubleLocalizedAnnulus K j h f x else 0)-
    heatConvolution (heatScale (l i-h)) (doubleLocalizedAnnulus K j h f) x=
      ∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*boundarySmallPair (j-h) (l i-h)
        (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
    intro j
    let G:=fun c:ℕ=>heatSmallPair 0 (j-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f))
    have hG:∀c,BoundedData volume (fun y=>(doubleHeatCoeff c:ℂ)*G c y):=
      fun c=>(((hf.heatSmallPair c (j-h)).annulus hmK hK _).heatSmallPair 0 _).const_mul_plane _
    have hEq:doubleLocalizedAnnulus K j h f=(fun y=>∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*G c y):=
      funext (singleDoubleLocalizedAnnulus_eq hmK hK j h hf)
    rw [hEq,heatConvolution_finset_sum _ _ _ hG]
    simp_rw [heatConvolution_const_mul]
    unfold boundarySmallPair
    by_cases hh:l i≤j
    · simp only [hh,if_true,show l i-h≤j-h by omega]
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      unfold G
      ring
    · simp only [hh,if_false,show ¬l i-h≤j-h by omega,zero_sub]
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      unfold G
      ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [←Finset.mul_sum]
  congr 1
  let T:=S.image (fun j=>j-l i)
  have hT:T⊆boundaryOffsets S l:=by
    intro k hk
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩
  have hEq:∑k∈T,boundaryComponent K S l h k c f i x=
      ∑j∈S,boundarySmallPair (j-h) (l i-h) (actualAnnulusAt K ((2:ℝ)^j) (heatSmallPair c (j-h) f)) x:=by
    unfold T
    rw [Finset.sum_image (fun j _ j' _ h=>sub_left_injective h)]
    apply Finset.sum_congr rfl
    intro j hj
    unfold boundaryComponent boundaryInput
    rw [show l i+(j-l i)=j by ring,if_pos hj]
  rw [←hEq]
  apply Finset.sum_subset hT
  intro k hk hnt
  have hn:¬l i+k∈S:=by
    intro hmem
    exact hnt (Finset.mem_image.mpr ⟨l i+k,hmem,by ring⟩)
  unfold boundaryComponent boundaryInput
  rw [if_neg hn]
  exact boundarySmallPair_zero _ _ _

lemma boundaryGeom_sum (S:Finset ℤ):∑k∈S,boundaryGeom k≤4:=by
  have hPt:∀k:ℤ,boundaryGeom k≤1*halfGeom^(dyadicDistance k 0):=by
    intro k
    unfold boundaryGeom dyadicDistance halfGeom
    rw [sub_zero,zpow_neg,zpow_natCast,←inv_pow,ENNReal.ofReal_pow (by norm_num:0≤(4:ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ)),ENNReal.ofReal_ofNat,one_mul]
    exact pow_le_pow_left' (by norm_num:(4:ℝ≥0∞)⁻¹≤2⁻¹) _
  exact (centered_geometric_sum _ 1 0 S hPt).trans_eq (by norm_num)

def doubleBoundaryNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (∑c∈Finset.range 29,(doubleHeatCoeff c:ℝ≥0∞))*4*boundaryComponentNormC K p
theorem actual_doubleLocalizedBoundary_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    vectorLpNorm p (fun i=>doubleLocalizedBoundary K S h (l i) f)≤
      doubleBoundaryNormC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let T:=boundaryOffsets S l
  let G:=fun c k=>boundaryComponent K S l h k c f
  let F:=fun c i x=>∑k∈T,G c k i x
  have hmG:∀c k i,Measurable (G c k i):=fun c k i=>(boundaryComponent_boundedData hmK hK S l h k c hf i).1
  have hmF:∀c i,Measurable (F c i):=fun c i=>Finset.measurable_sum _ (fun k _=>hmG c k i)
  have hEq:(fun i=>doubleLocalizedBoundary K S h (l i) f)=(fun i x=>∑c∈Finset.range 29,(doubleHeatCoeff c:ℂ)*F c i x):=by
    funext i x
    exact actual_doubleLocalizedBoundary_eq hmK hK S l h hf i x
  rw [hEq]
  refine (vectorLpNorm_finset_triangle hp.le (Finset.range 29) (fun c i y=>(doubleHeatCoeff c:ℂ)*F c i y) (fun c i=>measurable_const.fun_mul (hmF c i))).trans ?_
  simp_rw [vectorLpNorm_smul hp.le (F _) (hmF _)]
  let C:=boundaryComponentNormC K p
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  have hF:∀c,vectorLpNorm p (F c)≤4*C*J:=by
    intro c
    refine (vectorLpNorm_finset_triangle hp.le T (G c) (hmG c)).trans ?_
    have h:=Finset.sum_le_sum (s:=T) (fun k _=>actual_boundaryComponent_Lp hmK hK S l hl h k c hf hp)
    rw [←Finset.sum_mul,←Finset.mul_sum] at h
    refine h.trans ?_
    unfold C J
    exact (mul_le_mul_left (mul_le_mul_right (boundaryGeom_sum T) _) _).trans_eq (by ring)
  have hh:=Finset.sum_le_sum (s:=Finset.range 29) (fun c _=>mul_le_mul_right (hF c) (ENNReal.ofReal ‖(doubleHeatCoeff c:ℂ)‖))
  refine hh.trans_eq ?_
  rw [←Finset.sum_mul]
  have he':(∑c∈Finset.range 29,ENNReal.ofReal ‖(doubleHeatCoeff c:ℂ)‖)=∑c∈Finset.range 29,(doubleHeatCoeff c:ℝ≥0∞):=by
    apply Finset.sum_congr rfl
    intro c hc
    norm_num
  rw [he']
  unfold doubleBoundaryNormC C J
  ring
end
end R324

end

/-! ## R324.ActualFixedCore -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

def fixedHeld (a:ℕ→ℝ)(c:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if c < |a (k+1)-fixedHeld a c k| then a (k+1) else fixedHeld a c k
def fixedPending (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=a k-fixedHeld a c k
def fixedResetSquare (a:ℕ→ℝ)(c:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c < |a j-fixedHeld a c (j-1)| then
    (a j-fixedHeld a c (j-1))^2 else 0
def fixedCompletedEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  ∑j∈Finset.range (k+1),fixedResetSquare a c j
def fixedTotalEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  fixedCompletedEnergy a c k+(fixedPending a c k)^2
lemma fixedResetSquare_nonneg (a:ℕ→ℝ)(c:ℝ)(j:ℕ):0≤fixedResetSquare a c j:=by
  unfold fixedResetSquare
  split_ifs <;> positivity
lemma fixedCompleted_nonneg (a:ℕ→ℝ)(c:ℝ)(k:ℕ):0≤fixedCompletedEnergy a c k:=
  Finset.sum_nonneg (fun j _=>fixedResetSquare_nonneg _ _ _)
lemma fixedHeld_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedHeld a c k=heldValue a c k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [fixedHeld,heldValue,ih]
lemma fixedPending_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedPending a c k=pendingValue a c k:=by
  unfold fixedPending pendingValue;rw [fixedHeld_eq]
lemma fixedCompleted_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedCompletedEnergy a c k=completedEnergy a c k:=by
  induction k with
  | zero=>simp [fixedCompletedEnergy,fixedResetSquare,completedEnergy]
  | succ k ih=>
    unfold fixedCompletedEnergy
    rw [Finset.sum_range_succ,←fixedCompletedEnergy,ih,completedEnergy,fixedResetSquare,if_neg (by omega),Nat.add_sub_cancel,fixedHeld_eq]
lemma fixedTotal_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedTotalEnergy a c k=totalGreedyEnergy a c k:=by
  unfold fixedTotalEnergy totalGreedyEnergy;rw [fixedCompleted_eq,fixedPending_eq]
lemma fixedTotalEnergy_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedTotalEnergy a c (k+1)=fixedTotalEnergy a c k+(a (k+1)-a k)^2+2*fixedPending a c k*(a (k+1)-a k):=by
  simp_rw [fixedTotal_eq,fixedPending_eq];exact totalGreedyEnergy_step _ _ _
lemma fixedHeld_bound (a:ℕ→ℝ)(c:ℝ)(k:ℕ):|fixedHeld a c k|≤runningAbsMax a k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold fixedHeld
    split_ifs
    · exact runningAbsMax_ge _ le_rfl
    · exact ih.trans (runningAbsMax_mono _ (Nat.le_succ _))
lemma fixedPending_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤c)(k:ℕ):|fixedPending a c k|≤2*runningAbsMax a k:=
  (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤k from le_rfl),fixedHeld_bound a c k])
variable {X:Type*}[MeasurableSpace X]{f:ℕ→X→ℝ}
lemma fixedHeld_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>fixedHeld (fun j=>f j x) c k):=by
  simp_rw [fixedHeld_eq];exact heldValue_measurable hm c k
lemma fixedPending_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>fixedPending (fun j=>f j x) c k):=by
  simp_rw [fixedPending_eq];exact pendingValue_measurable hm c k
lemma fixedResetSquare_measurable (hm:∀k,Measurable (f k))(c:ℝ)(j:ℕ):
    Measurable (fun x=>fixedResetSquare (fun i=>f i x) c j):=by
  unfold fixedResetSquare
  split_ifs
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const ((hm j).sub (fixedHeld_measurable hm c (j-1))).abs)
      (((hm j).sub (fixedHeld_measurable hm c (j-1))).pow_const 2) measurable_const
lemma fixedCompletedEnergy_measurable (hm:∀k,Measurable (f k))(c:ℝ)(N:ℕ):
    Measurable (fun x=>fixedCompletedEnergy (fun i=>f i x) c N):=
  Finset.measurable_sum _ (fun j _=>fixedResetSquare_measurable hm c j)
lemma fixedHeld_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    fixedHeld a c k=fixedHeld b c k:=by simp_rw [fixedHeld_eq];exact heldValue_prefix_congr c k h
lemma fixedPending_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    fixedPending a c k=fixedPending b c k:=by simp_rw [fixedPending_eq];exact pendingValue_prefix_congr c k h
end
end R324

end

/-! ## R324.ActualFixedPowerAlgebra -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma fixedCompleted_zero (a:ℕ→ℝ)(c:ℝ):fixedCompletedEnergy a c 0=0:=by simp [fixedCompletedEnergy,fixedResetSquare]
lemma fixedCompleted_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedCompletedEnergy a c (k+1)=fixedCompletedEnergy a c k+fixedResetSquare a c (k+1):=by
  unfold fixedCompletedEnergy
  rw [Finset.sum_range_succ]
lemma fixedCompleted_mono (a:ℕ→ℝ)(c:ℝ):Monotone (fixedCompletedEnergy a c):=
  monotone_nat_of_le_succ (fun k=>by rw [fixedCompleted_step];exact le_add_of_nonneg_right (fixedResetSquare_nonneg _ _ _))
lemma fixedResetSquare_le_absMax (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedResetSquare a c k≤4*(runningAbsMax a k)^2:=by
  unfold fixedResetSquare
  split_ifs with hj hr
  · positivity
  · have hB:|a k-fixedHeld a c (k-1)|≤2*runningAbsMax a k:=
      (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤k from le_rfl),
        (fixedHeld_bound a c (k-1)).trans (runningAbsMax_mono a (Nat.sub_le _ _))])
    have h:=pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith only [h]
  · positivity
lemma fixedWeight_increment_pending_zero (a:ℕ→ℝ)(c r:ℝ)(k:ℕ):
    ((fixedCompletedEnergy a c (k+1))^(r-1)-(fixedCompletedEnergy a c k)^(r-1))*
      (fixedPending a c (k+1))^2=0:=by
  by_cases h:c < |a (k+1)-fixedHeld a c k|
  · rw [fixedPending,fixedHeld,if_pos h,sub_self,zero_pow (by norm_num:2≠0),mul_zero]
  · rw [fixedCompleted_step]
    have he:fixedResetSquare a c (k+1)=0:=by unfold fixedResetSquare;rw [if_neg (by omega),Nat.add_sub_cancel,if_neg h]
    rw [he,add_zero,sub_self,zero_mul]

/-- Literal predictable weighted completed-energy payment; exact
compensation term vanishes whenever a new adaptive reset occurs. -/
lemma fixed_weighted_completed_le_total (a:ℕ→ℝ)(c r:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*fixedResetSquare a c (k+1))≤
    ∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*
      (fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k):=by
  let w:=fun k=>(fixedCompletedEnergy a c k)^(r-1)
  let H:=fun k=>w k*(fixedPending a c k)^2
  have hIdentity:∀k,w k*(fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k)=
      w k*fixedResetSquare a c (k+1)+(H (k+1)-H k):=by
    intro k
    unfold fixedTotalEnergy H
    rw [fixedCompleted_step]
    have h:=fixedWeight_increment_pending_zero a c r k
    change (w (k+1)-w k)*(fixedPending a c (k+1))^2=0 at h
    rw [sub_mul] at h
    ring_nf at h ⊢
    linarith only [h]
  change (∑k∈Finset.range N,w k*fixedResetSquare a c (k+1))≤∑k∈Finset.range N,w k*(fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k)
  simp_rw [hIdentity,Finset.sum_add_distrib]
  have hTel:∑k∈Finset.range N,(H (k+1)-H k)=H N-H 0:=Finset.sum_range_sub H N
  have h0:H 0=0:=by unfold H; simp [fixedPending,fixedHeld]
  rw [hTel,h0,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _) (sq_nonneg _))

lemma fixed_completed_power_budget (a:ℕ→ℝ)(c:ℝ){r:ℝ}(hr:1<r)(N:ℕ):
    (fixedCompletedEnergy a c N)^r≤r*(2:ℝ)^(r-1)*
      ((∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*fixedResetSquare a c (k+1))+
      (4*(runningAbsMax a N)^2)^(r-1)*fixedCompletedEnergy a c N):=by
  let C:=fixedCompletedEnergy a c
  let d:=fun k=>fixedResetSquare a c (k+1)
  let G:=4*(runningAbsMax a N)^2
  let H:=r*(2:ℝ)^(r-1)
  have hH:0≤H:=by unfold H;positivity
  have hC:∀k,0≤C k:=fun k=>fixedCompleted_nonneg a c k
  have hd:∀k,0≤d k:=fun k=>fixedResetSquare_nonneg _ _ _
  have hInc:∀k,C (k+1)=C k+d k:=fixedCompleted_step a c
  have hB:∀k<N,d k≤G:=fun k hk=>(fixedResetSquare_le_absMax _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (by omega)) 2) (by norm_num))
  have hPay:∀k<N,C (k+1)^r-C k^r≤H*(C k^(r-1)*d k+G^(r-1)*d k):=by
    intro k hk
    refine (power_increment_upper (hC k) (fixedCompleted_mono a c (Nat.le_succ _)) hr).trans ?_
    change r*C (k+1)^(r-1)*(C (k+1)-C k)≤_
    rw [hInc,add_sub_cancel_left,show H*(C k^(r-1)*d k+G^(r-1)*d k)=r*((2:ℝ)^(r-1)*(C k^(r-1)+G^(r-1)))*d k by unfold H;ring]
    apply mul_le_mul_of_nonneg_right _ (hd k)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (real_rpow_add_coarse (hC k) (hd k) (by linarith:0≤r-1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (Real.rpow_le_rpow (hd k) (hB k hk) (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
  have hTel:∑k∈Finset.range N,(C (k+1)^r-C k^r)=C N^r:=by
    have h:=Finset.sum_range_sub (fun k=>C k^r) N
    change (∑k∈Finset.range N,(C (k+1)^r-C k^r))=C N^r-C 0^r at h
    rw [show C 0=0 from fixedCompleted_zero a c,Real.zero_rpow (by linarith:r≠0),sub_zero] at h
    exact h
  have hdSum:∑k∈Finset.range N,d k=C N:=by
    have h:∀J:ℕ,∑k∈Finset.range J,d k=C J:=by
      intro J
      induction J with
      | zero=>simp [C,fixedCompleted_zero]
      | succ J ih=>rw [Finset.sum_range_succ,ih,hInc]
    exact h N
  rw [←hTel]
  refine (Finset.sum_le_sum (fun k hk=>hPay k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hdSum]
end
end R324

end

/-! ## R324.ActualFixedBregmanEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def fixedBregmanReset (a:ℕ→ℝ)(c p:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c < |a j-fixedHeld a c (j-1)| then
    powerBregman p (fixedHeld a c (j-1)) (a j) else 0
def fixedBregmanCompleted (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  ∑j∈Finset.range (N+1),fixedBregmanReset a c p j
def fixedBregmanTotal (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  fixedBregmanCompleted a c p N+powerBregman p (fixedHeld a c N) (a N)

lemma fixedBregmanReset_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(j:ℕ):0≤fixedBregmanReset a c p j:=by
  unfold fixedBregmanReset
  split_ifs <;> first | exact le_rfl | exact powerBregman_nonneg hp _ _
lemma fixedBregmanTotal_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(N:ℕ):0≤fixedBregmanTotal a c p N:=
  add_nonneg (Finset.sum_nonneg (fun j _=>fixedBregmanReset_nonneg a c hp j)) (powerBregman_nonneg hp _ _)
lemma fixedBregmanTotal_zero (a:ℕ→ℝ)(c p:ℝ):fixedBregmanTotal a c p 0=0:=by
  simp [fixedBregmanTotal,fixedBregmanCompleted,fixedBregmanReset,powerBregman,fixedHeld]
lemma fixedBregmanTotal_step (a:ℕ→ℝ)(c p:ℝ)(k:ℕ):
    fixedBregmanTotal a c p (k+1)=fixedBregmanTotal a c p k+
      (powerPhi p (a (k+1))-powerPhi p (a k))-powerGrad p (fixedHeld a c k)*(a (k+1)-a k):=by
  unfold fixedBregmanTotal fixedBregmanCompleted
  rw [Finset.sum_range_succ,fixedBregmanReset,if_neg (by omega),Nat.add_sub_cancel]
  rw [fixedHeld]
  split_ifs <;> unfold powerBregman <;> ring

lemma fixedCompleted_le_absMax (a:ℕ→ℝ)(c:ℝ)(N:ℕ):
    fixedCompletedEnergy a c N≤(N+1:ℝ)*(4*(runningAbsMax a N)^2):=by
  unfold fixedCompletedEnergy
  refine (Finset.sum_le_sum (g:=fun (_:ℕ)=>4*(runningAbsMax a N)^2) fun j hj=>?_).trans_eq ?_
  · exact (fixedResetSquare_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2) (by norm_num))
  · simp [Finset.sum_const,nsmul_eq_mul]

lemma fixed_completed_lt_two_budget (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (runningAbsMax a N)^(p-2)*fixedCompletedEnergy a c N≤
      (2/(p*(p-1)))*fixedBregmanTotal a c p N:=by
  let G:=runningAbsMax a N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hP:0<p*(p-1):=mul_pos (by linarith) (by linarith)
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hC:fixedCompletedEnergy a c N=0:=le_antisymm (by
        have hh:=fixedCompleted_le_absMax a c N
        change fixedCompletedEnergy a c N≤(N+1:ℝ)*(4*G^2) at hh
        rw [←hz] at hh
        simpa using hh) (fixedCompleted_nonneg _ _ _)
    rw [hC,mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (hP.le)) (fixedBregmanTotal_nonneg _ _ hp _)
  have hK:∀j≤N,(1/2:ℝ)*lowerPowerCurvature p G*fixedResetSquare a c j≤fixedBregmanReset a c p j:=by
    intro j hj
    unfold fixedResetSquare fixedBregmanReset
    by_cases hj0:j=0
    · simp [hj0]
    · rw [if_neg hj0,if_neg hj0]
      split_ifs with hr
      · exact powerBregman_strong_lower hp hp2 hG ((fixedHeld_bound a c (j-1)).trans (runningAbsMax_mono a (by omega))) (runningAbsMax_ge a hj)
      · simp
  have hS:(1/2:ℝ)*lowerPowerCurvature p G*fixedCompletedEnergy a c N≤fixedBregmanCompleted a c p N:=by
    unfold fixedCompletedEnergy fixedBregmanCompleted
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hK j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hE:=hS.trans (show fixedBregmanCompleted a c p N≤fixedBregmanTotal a c p N from
    le_add_of_nonneg_right (powerBregman_nonneg hp _ _))
  unfold lowerPowerCurvature at hE
  change G^(p-2)*fixedCompletedEnergy a c N≤_
  calc
    _=(2/(p*(p-1)))*((1/2:ℝ)*(p*(p-1)*G^(p-2))*fixedCompletedEnergy a c N):=by field_simp [hP.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left hE (by positivity)

lemma fixed_completed_power_lt_two_bound (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (fixedCompletedEnergy a c N)^(p/2)≤
      (2/(p*(p-1)))*fixedBregmanTotal a c p N+(runningAbsMax a N)^p:=by
  let G:=runningAbsMax a N
  let C:=fixedCompletedEnergy a c N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hC:0≤C:=fixedCompleted_nonneg _ _ _
  have hP:0<p:=by linarith
  have h1:0≤p/2:=by positivity
  have h2:0≤1-p/2:=by linarith
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hh:=fixedCompleted_le_absMax a c N
    change C≤(N+1:ℝ)*(4*G^2) at hh
    have hC0:C=0:=le_antisymm (by simpa [←hz] using hh) hC
    change C^(p/2)≤_
    rw [hC0,Real.zero_rpow (ne_of_gt (div_pos hP (by norm_num)))]
    exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hP.le (by linarith))) (fixedBregmanTotal_nonneg _ _ hp _)) (Real.rpow_nonneg hG0 _)
  let Z:=G^(p-2)*C
  have hZ:0≤Z:=mul_nonneg (Real.rpow_nonneg hG0 _) hC
  have he:C^(p/2)=Z^(p/2)*(G^p)^(1-p/2):=by
    unfold Z
    rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) hC,←Real.rpow_mul hG0,←Real.rpow_mul hG0]
    rw [mul_comm (G^((p-2)*(p/2))) (C^(p/2)),mul_assoc,←Real.rpow_add hG]
    rw [show (p-2)*(p/2)+p*(1-p/2)=0 by ring,Real.rpow_zero,mul_one]
  change C^(p/2)≤_
  rw [he]
  calc
    _≤(Z+G^p)^(p/2)*(Z+G^p)^(1-p/2):=mul_le_mul
      (Real.rpow_le_rpow hZ (le_add_of_nonneg_right (Real.rpow_nonneg hG0 _)) h1)
      (Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) (le_add_of_nonneg_left hZ) h2)
      (Real.rpow_nonneg (Real.rpow_nonneg hG0 _) _) (Real.rpow_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) _)
    _=(Z+G^p)^(p/2+(1-p/2)):=(Real.rpow_add_of_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) h1 h2).symm
    _=Z+G^p:=by rw [show p/2+(1-p/2)=1 by ring,Real.rpow_one]
    _≤_:=add_le_add_left (fixed_completed_lt_two_budget a c hp hp2 N) _
end
end R324

end

/-! ## R324.ActualFixedBregmanLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma actual_fixed_cross_zero_Bregman_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hp:1<p)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (fixedHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>fixedBregmanTotal (fun i=>f i x) c p N) μ∧
      (∫x,fixedBregmanTotal (fun i=>f i x) c p N ∂μ)≤∫x,powerPhi p (f N x) ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>fixedBregmanTotal (fun i=>f i x) c p k
  let H:ℕ→X→ℝ:=fun k x=>powerGrad p (fixedHeld (fun i=>f i x) c k)
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  let P:ℕ→X→ℝ:=fun k x=>powerPhi p (f k x)
  have hP:∀k,Integrable (P k) μ:=fun k=>integrable_power_of_bounded (hf k) (hM k) hM0 hp.le
  have hD:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hHm:∀k,Measurable (H k):=fun k=>(powerGrad_measurable p).comp (fixedHeld_measurable hm c k)
  have hHb:∀k x,|H k x|≤p*M^(p-1):=by
    intro k x
    unfold H
    rw [powerGrad_abs hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ((fixedHeld_bound _ _ _).trans
      (runningAbsMax_le _ (fun j=>hM j x) _)) (by linarith)) (by linarith)
  have hHd:∀k,Integrable (fun x=>H k x*d k x) μ:=fun k=>by
    simpa only [mul_comm] using (hD k).bdd_mul_uniform (hHm k).aestronglyMeasurable
      ⟨p*M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hHb k x⟩
  have he:∀k,e (k+1)=(fun x=>e k x+(P (k+1) x-P k x)-H k x*d k x):=fun k=>funext fun x=>fixedBregmanTotal_step _ _ _ _
  have hI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,fixedBregmanTotal_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>rw [he];exact (ih.add ((hP _).sub (hP _))).sub (hHd k)
  have hB:∀k,(∫x,e k x ∂μ)≤∫x,P k x ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>fixedBregmanTotal_zero _ _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>Real.rpow_nonneg (abs_nonneg _) _
    | succ k ih=>
      rw [he]
      have hE:=integral_sub ((hI k).add ((hP (k+1)).sub (hP k))) (hHd k)
      simp only [Pi.add_apply,Pi.sub_apply] at hE
      have hAdd:=integral_add (hI k) ((hP (k+1)).sub (hP k))
      have hSub:=integral_sub (hP (k+1)) (hP k)
      simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub
      rw [hE,hAdd,hSub,
        show (∫x,H k x*d k x ∂μ)=0 from hCross k,sub_zero]
      linarith
  exact ⟨hI N,hB N⟩

theorem actual_fixed_completed_Lp_below_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hp:1<p)(hp2:p≤2)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (fixedHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>f i x) c N)^(p/2)) ∂μ)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  obtain ⟨hI,hB⟩:=actual_fixed_cross_zero_Bregman_energy hm hf hM0 hM hp N hCross
  have hN:∀x,0≤fixedBregmanTotal (fun i=>f i x) c p N:=fun x=>fixedBregmanTotal_nonneg _ _ hp _
  let C:=2/(p*(p-1))
  have hC:0<C:=div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  let e:=fun x=>fixedBregmanTotal (fun i=>f i x) c p N
  have hEm:Measurable e:=by
    unfold e fixedBregmanTotal fixedBregmanCompleted
    apply Measurable.add
    · exact Finset.measurable_sum _ (fun j _=>by
        unfold fixedBregmanReset
        by_cases hj:j=0
        · simp [hj]
        · simp only [if_neg hj]
          apply Measurable.ite (measurableSet_lt (measurable_const)
            ((hm j).sub (fixedHeld_measurable hm c (j-1))).abs)
          unfold powerBregman
          exact (((powerPhi_measurable p).comp (hm j)).sub ((powerPhi_measurable p).comp (fixedHeld_measurable hm c (j-1)))).sub
            (((powerGrad_measurable p).comp (fixedHeld_measurable hm c (j-1))).mul ((hm j).sub (fixedHeld_measurable hm c (j-1))))
          exact measurable_const)
    · unfold powerBregman
      exact (((powerPhi_measurable p).comp (hm N)).sub ((powerPhi_measurable p).comp (fixedHeld_measurable hm c N))).sub
        (((powerGrad_measurable p).comp (fixedHeld_measurable hm c N)).mul ((hm N).sub (fixedHeld_measurable hm c N)))
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hE:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPt:∀x,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>f i x) c N)^(p/2))≤
      ENNReal.ofReal C*ENNReal.ofReal (e x)+ENNReal.ofReal ((G x)^p):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (fixed_completed_power_lt_two_bound (fun i=>f i x) c hp hp2 N)).trans_eq ?_
    change ENNReal.ofReal (C*e x+(G x)^p)=_
    rw [ENNReal.ofReal_add (mul_nonneg hC.le (hN x)) (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _),ENNReal.ofReal_mul hC.le]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left (measurable_const.fun_mul hEm.ennreal_ofReal),lintegral_const_mul _ hEm.ennreal_ofReal]
  exact (add_le_add (mul_le_mul_right hE _) hMax).trans_eq (by unfold C;ring)

theorem actual_heatPath_fixed_completed_Lp_below_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hp:1<p)(hp2:p≤2):
    (∫⁻z,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:0≤M:=(abs_nonneg (g 0)).trans (hM 0)
  apply actual_fixed_completed_Lp_below_two (fun k=>heatPath_measurable s hmg k)
    (fun k=>heatPath_integrable s hmg hg hM k) hM0 (heatPath_bound s hmg hM) hp hp2 (n+1) _
    (actual_heatPath_max_Lp s hs hmg hg hM hp)
  intro k
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerGrad p (fixedHeld (fun j=>heatPath s g j z) c k)
  apply actual_heatPath_cross_zero s hs hmg hg hM k B
    ((powerGrad_measurable p).comp (fixedHeld_measurable (fun j=>heatPath_measurable s hmg j) c k))
    (fun z=>by unfold B;rw [powerGrad_abs hp];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      ((fixedHeld_bound _ _ _).trans (runningAbsMax_le _ (fun j=>heatPath_bound s hmg hM j z) _)) (by linarith)) (by linarith))
  intro i hi x z t
  unfold B
  congr 1
  apply fixedHeld_prefix_congr
  intro j hj
  exact heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
end
end R324

end

/-! ## R324.ActualFixedAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma fixedCompleted_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M:ℝ}(hM:∀k x,|f k x|≤M)(c:ℝ)(N:ℕ):
    Integrable (fun x=>fixedCompletedEnergy (fun i=>f i x) c N) μ:=by
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (4*(N+1))).mono' (fixedCompletedEnergy_measurable hm c N).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖fixedCompletedEnergy (fun i=>f i x) c N‖≤4*(N+1)*G x^2
    rw [Real.norm_of_nonneg (fixedCompleted_nonneg _ _ _)]
    exact (fixedCompleted_le_absMax _ _ _).trans_eq (by unfold G;ring)

lemma fixedTotal_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤M)(hc:0≤c)(N:ℕ):
    Integrable (fun x=>fixedTotalEnergy (fun i=>f i x) c N) μ:=by
  unfold fixedTotalEnergy
  apply (fixedCompleted_integrable hm hf hM c N).add
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (2^2)).mono' ((fixedPending_measurable hm c N).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖(fixedPending (fun i=>f i x) c N)^2‖≤2^2*G x^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h:=pow_le_pow_left₀ (abs_nonneg _) (fixedPending_bound (fun i=>f i x) hc N) 2
    rw [sq_abs,mul_pow] at h
    exact h

/-- Above-two actual adaptive energy comparison; predictable positive
weights are the previous completed-energy power. -/
theorem actual_fixed_weighted_integral_payment (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hc:0≤c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(fixedCompletedEnergy (fun i=>f i x) c k)^(r-1)*fixedPending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(fixedCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0):
    (∫x,∑k∈Finset.range N,(fixedCompletedEnergy (fun i=>f i x) c k)^(r-1)*fixedResetSquare (fun i=>f i x) c (k+1) ∂μ)≤
      ∫x,(fixedCompletedEnergy (fun i=>f i x) c N)^(r-1)*(f N x)^2 ∂μ:=by
  let a:=fun x i=>f i x
  let C:=fun k x=>fixedCompletedEnergy (a x) c k
  let W:=fun k x=>(C k x)^(r-1)
  let E:=fun k x=>fixedTotalEnergy (a x) c k
  let P:=fun k x=>fixedPending (a x) c k
  let D:=fun k x=>f (k+1) x-f k x
  let R:=fun k x=>fixedResetSquare (a x) c (k+1)
  let T:=fun k x=> W k x*(E (k+1) x-E k x)
  let F:=fun k x=> W k x*((f (k+1) x)^2-(f k x)^2)
  let Wb:=fun k=>((k+1:ℝ)*(4*M^2))^(r-1)
  have hW0:∀k x,0≤W k x:=fun k x=>Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _
  have hWm:∀k,Measurable (W k):=fun k=>(fixedCompletedEnergy_measurable hm c k).pow_const _
  have hWb:∀k x,‖W k x‖≤Wb k:=by
    intro k x
    rw [Real.norm_of_nonneg (hW0 k x)]
    apply Real.rpow_le_rpow (fixedCompleted_nonneg _ _ _) _ (by linarith)
    refine (fixedCompleted_le_absMax _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _)
      (runningAbsMax_le _ (fun j=>hM j x) _) 2) (by norm_num)) (by positivity)
  have hEI:∀k,Integrable (E k) μ:=fun k=>fixedTotal_integrable hm hf hM hc k
  have hRI:∀k,Integrable (R k) μ:=fun k=>by
    have hC1:=fixedCompleted_integrable hm hf hM c (k+1)
    have hC0:=fixedCompleted_integrable hm hf hM c k
    exact (hC1.sub hC0).congr (Eventually.of_forall fun x=>by change C (k+1) x-C k x=R k x;rw [show C (k+1) x=C k x+R k x from fixedCompleted_step _ _ _];ring)
  have hTI:∀k,Integrable (T k) μ:=fun k=>by
    simpa only [T,Pi.sub_apply,mul_comm] using ((hEI (k+1)).sub (hEI k)).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hRIW:∀k,Integrable (fun x=>W k x*R k x) μ:=fun k=>by
    simpa only [mul_comm] using (hRI k).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hF2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have hFI:∀k,Integrable (F k) μ:=fun k=>by
    simpa only [F,Pi.sub_apply,mul_comm] using ((hF2 (k+1)).sub (hF2 k)).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hFN:Integrable (fun x=>W N x*(f N x)^2) μ:=by
    simpa only [mul_comm] using (hF2 N).bdd_mul_uniform (hWm N).aestronglyMeasurable ⟨Wb N,hWb N⟩
  have hD:∀k,Integrable (D k) μ:=fun k=>(hf _).sub (hf _)
  have hWPI:∀k,Integrable (fun x=>W k x*P k x*D k x) μ:=fun k=>by
    simpa only [mul_comm,←mul_assoc] using (hD k).bdd_mul_uniform ((hWm k).fun_mul (fixedPending_measurable hm c k)).aestronglyMeasurable
      ⟨Wb k*(2*M),fun x=>by
        change ‖W k x*P k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (P k x)]
        exact mul_le_mul (hWb k x) ((fixedPending_bound _ hc _).trans (mul_le_mul_of_nonneg_left
          (runningAbsMax_le _ (fun j=>hM j x) _) (by norm_num))) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hWFI:∀k,Integrable (fun x=>W k x*f k x*D k x) μ:=fun k=>by
    simpa only [mul_comm,←mul_assoc] using (hD k).bdd_mul_uniform ((hWm k).fun_mul (hm k)).aestronglyMeasurable
      ⟨Wb k*M,fun x=>by
        change ‖W k x*f k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (f k x)]
        exact mul_le_mul (hWb k x) (hM k x) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hEq:∀k,(∫x,T k x ∂μ)=∫x,F k x ∂μ:=by
    intro k
    have he:∀x,T k x=F k x+2*(W k x*P k x*D k x)-2*(W k x*f k x*D k x):=by
      intro x
      unfold T F D
      rw [show E (k+1) x=E k x+(f (k+1) x-f k x)^2+2*P k x*(f (k+1) x-f k x) from fixedTotalEnergy_step _ _ _]
      ring
    simp_rw [he]
    have h1:=integral_sub ((hFI k).add ((hWPI k).const_mul 2)) ((hWFI k).const_mul 2)
    simp only [Pi.add_apply,Pi.sub_apply] at h1
    rw [h1,integral_add (hFI k) ((hWPI k).const_mul 2),integral_const_mul,integral_const_mul,
      show (∫x,W k x*P k x*D k x ∂μ)=0 from hCross k,
      show (∫x,W k x*f k x*D k x ∂μ)=0 from hCrossF k]
    simp
  have h1:(∫x,∑k∈Finset.range N,W k x*R k x ∂μ)≤∫x,∑k∈Finset.range N,T k x ∂μ:=
    integral_mono (integrable_finsetSum _ (fun k _=>hRIW k)) (integrable_finsetSum _ (fun k _=>hTI k))
      (fun x=>fixed_weighted_completed_le_total (a x) c r N)
  have h2:(∫x,∑k∈Finset.range N,T k x ∂μ)=∫x,∑k∈Finset.range N,F k x ∂μ:=by
    rw [integral_finsetSum _ (fun k _=>hTI k),integral_finsetSum _ (fun k _=>hFI k)]
    simp_rw [hEq]
  have h3:(∫x,∑k∈Finset.range N,F k x ∂μ)≤∫x,W N x*(f N x)^2 ∂μ:=
    integral_mono (integrable_finsetSum _ (fun k _=>hFI k)) hFN (fun x=>
      weighted_increasing_square_payment (fun k=>W k x) (fun k=>f k x)
        (fun i j hij=>Real.rpow_le_rpow (fixedCompleted_nonneg _ _ _) (fixedCompleted_mono _ _ hij) (by linarith))
        (fun k=>hW0 k x) N)
  exact h1.trans (h2.trans_le h3)
end
end R324

end

/-! ## R324.ActualFixedAboveLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma fixedCompleted_bounded (a:ℕ→ℝ){M:ℝ}(hM:∀k,|a k|≤M)(hM0:0≤M)(c:ℝ)(N:ℕ):
    fixedCompletedEnergy a c N≤(N+1:ℝ)*(4*M^2):=
  (fixedCompleted_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_le _ hM _) 2) (by norm_num)) (by positivity))

/-- Genuine high exponent adaptive reset energy on a measure space with
predictable payments; constants are independent of reset coefficient/depth. -/
theorem actual_fixed_completed_Lp_above_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤M)(hM:∀k x,|f k x|≤M)(hc:0≤c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(fixedCompletedEnergy (fun i=>f i x) c k)^(r-1)*fixedPending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(fixedCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^(2*r)) ∂μ)≤
      heatMaxLpC (2*r)*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>f i x) c N)^r) ∂μ)≤
      heatAdaptiveHighC r*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ):=by
  let a:=fun x i=>f i x
  let C:=fun x=>fixedCompletedEnergy (a x) c N
  let G:=fun x=>runningAbsMax (a x) N
  let H:=adaptiveHighH r
  let A:=adaptiveHighC1 r
  let B:=adaptiveHighC2 r
  let W:=fun x=>(C x)^(r-1)*(f N x)^2
  let V:=fun x=>(4*(G x)^2)^(r-1)*C x
  let P:=fun x=>∑k∈Finset.range N,(fixedCompletedEnergy (a x) c k)^(r-1)*fixedResetSquare (a x) c (k+1)
  have hH:0≤H:=by unfold H adaptiveHighH;positivity
  have hA:0≤A:=Real.rpow_nonneg (by positivity:0≤4*H) _
  have hB:0≤B:=mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) _) (Real.rpow_nonneg (by norm_num) _)
  have hC0:∀x,0≤C x:=fun x=>fixedCompleted_nonneg _ _ _
  have hG0:∀x,0≤G x:=fun x=>runningAbsMax_nonneg _ _
  have hCb:∀x,|C x|≤(N+1:ℝ)*(4*M^2):=fun x=>by rw [abs_of_nonneg (hC0 x)];exact fixedCompleted_bounded _ (fun k=>hM k x) hM0 _ _
  have hGb:∀x,|G x|≤M:=fun x=>by rw [abs_of_nonneg (hG0 x)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hCm:Measurable C:=fixedCompletedEnergy_measurable hm _ _
  have hGm:Measurable G:=runningAbsMax_measurable hm _
  have hCI:Integrable C μ:=fixedCompleted_integrable hm hf hM _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf _
  have hCp:Integrable (fun x=>(C x)^r) μ:=(integrable_power_of_bounded (p:=r) hCI hCb (by positivity) hr.le).congr
    (Eventually.of_forall fun x=>by change |C x|^r=C x^r;rw [abs_of_nonneg (hC0 x)])
  have hGp:Integrable (fun x=>(G x)^(2*r)) μ:=(integrable_power_of_bounded (p:=2*r) hGI hGb hM0 (by linarith)).congr
    (Eventually.of_forall fun x=>by change |G x|^(2*r)=G x^(2*r);rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^(2*r)) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 (by linarith)
  have hWI:Integrable W μ:=by
    simpa only [W,mul_comm] using (integrable_sq_of_bounded (hf N) (hM N)).bdd_mul_uniform
      (hCm.pow_const (r-1)).aestronglyMeasurable
      ⟨((N+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hC0 x) _)]
        exact Real.rpow_le_rpow (hC0 x) ((le_abs_self _).trans (hCb x)) (by linarith)⟩
  have hVI:Integrable V μ:=by
    simpa only [V,mul_comm] using hCI.bdd_mul_uniform ((measurable_const.fun_mul (hGm.pow_const (2:ℕ))).pow_const (r-1)).aestronglyMeasurable
      ⟨(4*M^2)^(r-1),fun x=>by
        change ‖((4:ℝ)*(G x)^2)^(r-1)‖ ≤ (4*M^2)^(r-1)
        have hP : 0 ≤ (4:ℝ)*(G x)^2 := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hP _)]
        apply Real.rpow_le_rpow hP _ (by linarith)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 x) ((le_abs_self _).trans (hGb x)) 2) (by norm_num)⟩
  have hPI:Integrable P μ:=by
    apply integrable_finsetSum
    intro k hk
    let Z:=fun x=>fixedCompletedEnergy (a x) c k
    let D:=fun x=>fixedResetSquare (a x) c (k+1)
    have hDI:Integrable D μ:=((fixedCompleted_integrable hm hf hM c (k+1)).sub
      (fixedCompleted_integrable hm hf hM c k)).congr (Eventually.of_forall fun x=>by
        change fixedCompletedEnergy (a x) c (k+1)-Z x=D x
        rw [fixedCompleted_step];ring)
    simpa only [Z,D,mul_comm] using hDI.bdd_mul_uniform ((fixedCompletedEnergy_measurable hm c k).pow_const (r-1)).aestronglyMeasurable
      ⟨((k+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _)]
        exact Real.rpow_le_rpow (fixedCompleted_nonneg _ _ _) (fixedCompleted_bounded _ (fun j=>hM j x) hM0 _ _) (by linarith)⟩
  have hBudget:(∫x,C x^r ∂μ)≤H*((∫x,W x ∂μ)+(∫x,V x ∂μ)):=by
    have h0:=integral_mono hCp ((hPI.add hVI).const_mul H)
      (fun x=>fixed_completed_power_budget (a x) c hr N)
    simp only [Pi.add_apply] at h0
    rw [integral_const_mul,integral_add hPI hVI] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (actual_fixed_weighted_integral_payment hm hf hM0 hM hc hr N hCross hCrossF) _) hH)
  have hWpay:H*(∫x,W x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*A*(∫x,|f N x|^(2*r) ∂μ):=by
    have hPt:∀x,H*W x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*A)*|f N x|^(2*r):=by
      intro x
      have h:=adaptive_power_young1 hr hH (hC0 x) (sq_nonneg (f N x))
      rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)] at h
      norm_num at h
      exact h
    have h:=integral_mono (hWI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hFp.const_mul ((1/4:ℝ)*A))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hFp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hVpay:H*(∫x,V x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*B*(∫x,(G x)^(2*r) ∂μ):=by
    have hPt:∀x,H*V x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*B)*(G x)^(2*r):=by
      intro x
      have h:=adaptive_power_young2 hr hH (hC0 x) (by positivity:0≤4*(G x)^2)
      have hPow:(4*(G x)^2)^r=(4:ℝ)^r*(G x)^(2*r):=by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),←Real.rpow_natCast,←Real.rpow_mul (hG0 x)]
        norm_num
      rw [hPow] at h
      change H*V x≤_
      convert h using 1
      unfold B adaptiveHighC2 H
      ring
    have h:=integral_mono (hVI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hGp.const_mul ((1/4:ℝ)*B))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hGp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hPay:(∫x,C x^r ∂μ)≤A*(∫x,|f N x|^(2*r) ∂μ)+B*(∫x,(G x)^(2*r) ∂μ):=by
    nlinarith only [hBudget,hWpay,hVpay,
      mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) (2*r)),
      mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) (2*r))]
  change (∫⁻x,ENNReal.ofReal ((C x)^r) ∂μ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hCp (Eventually.of_forall fun x=>Real.rpow_nonneg (hC0 x) _)]
  refine (ENNReal.ofReal_le_ofReal hPay).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) _))
      (mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) _)),
    ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,
    ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _)]
  exact (add_le_add_right (mul_le_mul_right hMax (ENNReal.ofReal B)) _).trans_eq (by unfold heatAdaptiveHighC A B;ring)

lemma fixedCompleted_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    fixedCompletedEnergy a c k=fixedCompletedEnergy b c k:=by
  induction k with
  | zero=>simp [fixedCompleted_zero]
  | succ k ih=>
    rw [fixedCompleted_step,fixedCompleted_step,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
    congr 1
    unfold fixedResetSquare
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [h (k+1) le_rfl,
      fixedHeld_prefix_congr c k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

theorem actual_heatPath_fixed_completed_Lp_above_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c r:ℝ}(hM:∀x,|g x|≤M)(hc:0≤c)(hr:1<r):
    (∫⁻z,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^r) ∂gaussianPathMeasure n s)≤
      heatAdaptiveHighC r*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^(2*r)) ∂gaussianPathMeasure n s):=by
  let f:=fun k=>heatPath (n:=n) s g k
  have hM0:0≤M:=(abs_nonneg (g 0)).trans (hM 0)
  have hm:∀k,Measurable (f k):=fun k=>heatPath_measurable s hmg k
  have hfm:∀k z,|f k z|≤M:=heatPath_bound s hmg hM
  apply actual_fixed_completed_Lp_above_two hm (fun k=>heatPath_integrable s hmg hg hM k) hM0 hfm hc hr (n+1) _ _
    (actual_heatPath_max_Lp s hs hmg hg hM (by linarith))
  · intro k
    let B:=fun z=>(fixedCompletedEnergy (fun j=>f j z) c k)^(r-1)*fixedPending (fun j=>f j z) c k
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((fixedCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (fixedPending_measurable hm c k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (fixedCompleted_nonneg _ _ _) (fixedCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          ((fixedPending_bound _ hc _).trans (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>hfm j z) _) (by norm_num)))
          (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [fixedCompleted_prefix_congr c k he,fixedPending_prefix_congr c k he]
  · intro k
    let B:=fun z=>(fixedCompletedEnergy (fun j=>f j z) c k)^(r-1)*f k z
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((fixedCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (hm k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (fixedCompleted_nonneg _ _ _) (fixedCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          (hfm k z) (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [fixedCompleted_prefix_congr c k he,he k le_rfl]
end
end R324

end

/-! ## R324.ActualJointJumpAverageLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

/-- True uniform jump averaging in a probability family: this is the
finite-path MSZ receiver needed by the random orthogonal frame reduction.
It does not postulate a norm equivalent to the jump quasi-seminorm. -/
theorem actual_joint_normalized_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s lam J:ℝ}(hr:1≤r)(hr2:r<2)(hs:0<s)(hrs:1≤r*s)(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→positiveMoment (ν.prod μ) s (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>
    greedyApprox_integrable ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  let C:ℝ≥0∞:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*geometricJumpFactor r s
  have hB:positiveMoment (ν.prod μ) s (fun z=>finiteVariationPower (b z) r)≤C:=
    greedy_variation_moment_bound (ν.prod μ) a ha hs hr0 hr2 hlam hJ hJump
  have hBraw:∫⁻z,(finiteVariationPower (b z) r)^s ∂ν.prod μ≤C^(max 1 s):=
    (positiveMoment_le_iff (ν.prod μ) hs _ C).1 hB
  have hPt:∀x,(finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r)^s≤
      ∫⁻y,(finiteVariationPower (b (y,x)) r)^s ∂ν:=by
    intro x
    have H:=finiteVariation_average_le (μ:=ν) (fun y=>b (y,x))
      (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) (hbi x) hr
    have hR:=ENNReal.rpow_le_rpow H (mul_pos hr0 hs).le
    rw [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] at hR
    refine hR.trans ?_
    have hv:=lintegral_prob_power_le ν (fun y=>finiteVariation (b (y,x)) r)
      (finiteVariation_measurable _ (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) _) hrs
    simpa only [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] using hv
  have hav:∫⁻x,(finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r)^s ∂μ≤C^(max 1 s):=
    (lintegral_mono hPt).trans ((lintegral_prod_symm _ ((finiteVariationPower_measurable b hb r).pow_const s).aemeasurable).symm.le.trans hBraw)
  have hVar:= (positiveMoment_le_iff μ hs _ C).2 hav
  let c:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  let G:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam)
  have hFG:∀x,F x≤G x:=by
    intro x
    exact finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
  have hM:∀x,c*(F x:ℝ≥0∞)≤finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r:=by
    intro x
    exact (mul_le_mul_right (by exact_mod_cast hFG x) c).trans
      (finiteJumpCount_variation_power hr0 (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hP:positiveMoment μ s (fun x=>c*(F x:ℝ≥0∞))≤C:=
    (positiveMoment_mono μ hs hM).trans hVar
  rw [positiveMoment_mul_const μ hs c hMe] at hP
  have hC:C=c^(min 1 s)*(ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s):=by
    unfold C c
    rw [←mul_assoc]
    congr 1
    have he:=layer_constant_budget hr0 hs hlam hJ (a:=1) (by norm_num)
    simpa using he.symm
  rw [hC] at hP
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  have hct:0<c^(min 1 s):=ENNReal.rpow_pos hc hcT
  have hctT:c^(min 1 s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hcT
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt hct) hctT).1 hP
end
end R324

end
