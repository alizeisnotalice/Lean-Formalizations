module

public import R324.ActualComplexDualLp
public import R324.ActualShortOffsetAELimit
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import R324.ActualAngularAtomCosts
public import R324.FiniteDisjointPath

/-! ## Directional.ScalarHeatSquare -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Complex Real ProbabilityTheory R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def planeProdEquiv : Plane ≃ᵐ ℝ×ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=> ℝ)).toHomeomorph.toMeasurableEquiv.trans
    MeasurableEquiv.finTwoArrow
lemma planeProdEquiv_apply (x:Plane):planeProdEquiv x=(x 0,x 1):=rfl
lemma planeProdEquiv_symm_apply (p:ℝ×ℝ):planeProdEquiv.symm p=gaussianCoords p:=by
  ext i
  fin_cases i  <;>  rfl
lemma planeProdEquiv_preserving:MeasurePreserving planeProdEquiv volume volume:=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
lemma gaussianCoords_preserving:MeasurePreserving gaussianCoords volume volume:=by
  exact planeProdEquiv_preserving.symm planeProdEquiv

def scalarHeat (v:ℝ≥0)(f:ℝ → ℂ)(x:ℝ):ℂ:=∫z,f (x-z) ∂gaussianReal 0 v
lemma scalarHeat_measurable (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f):Measurable (scalarHeat v f):=
  ((hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=gaussianReal 0 v)).measurable
lemma scalarHeat_bound (v:ℝ≥0){f:ℝ → ℂ}{M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:ℝ):‖scalarHeat v f x‖ ≤ M:=by
  unfold scalarHeat
  simpa using norm_integral_le_of_norm_le_const (μ:=gaussianReal 0 v) (f:=fun z:ℝ=>f (x-z)) (Eventually.of_forall fun z=>hM (x-z))
lemma scalarHeat_product (v:ℝ≥0){f g:ℝ → ℂ}(hf:Measurable f)(hg:Measurable g)(p:ℝ×ℝ):
    heatConvolution v (fun x=> f (x 0)*g (x 1)) (gaussianCoords p)=
      scalarHeat v f p.1*scalarHeat v g p.2:=by
  unfold heatConvolution planeGaussian scalarHeat
  have hmf:Measurable (fun z:Plane=> f ((gaussianCoords p-z) 0)*g ((gaussianCoords p-z) 1)):=by
    exact (hf.comp ((measurable_fst.comp planeProdEquiv.measurable).comp (measurable_const.sub measurable_id))).mul
      (hg.comp ((measurable_snd.comp planeProdEquiv.measurable).comp (measurable_const.sub measurable_id)))
  rw [integral_map gaussianCoords_measurable.aemeasurable hmf.aestronglyMeasurable]
  change (∫z:ℝ×ℝ,f (p.1-z.1)*g (p.2-z.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 v))=_
  exact integral_prod_mul (μ:=gaussianReal 0 v) (ν:=gaussianReal 0 v) (fun z:ℝ=>f (p.1-z)) (fun z:ℝ=>g (p.2-z))

def scalarStrip (n:ℕ)(u:ℝ):ℂ:=
  (Icc (-(n+1:ℝ)) (n+1:ℝ)).indicator (fun _=> 1) u
lemma scalarStrip_measurable (n:ℕ):Measurable (scalarStrip n):=
  measurable_const.indicator measurableSet_Icc
lemma scalarStrip_bound (n:ℕ)(u:ℝ):‖scalarStrip n u‖ ≤ 1:=by
  unfold scalarStrip
  by_cases h:u∈Icc (-(n+1:ℝ)) (n+1:ℝ)
  · rw [indicator_of_mem h];simp
  · rw [indicator_of_notMem h];simp
lemma scalarStrip_integrable (n:ℕ):Integrable (scalarStrip n):=by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const measure_Icc_lt_top.ne
lemma scalarStrip_moment (n:ℕ){p:ℝ}(hp:0 < p):
    (∫⁻u,ENNReal.ofReal (‖scalarStrip n u‖^p))=ENNReal.ofReal (2*(n+1:ℝ)):=by
  have he:∀u,ENNReal.ofReal (‖scalarStrip n u‖^p)=(Icc (-(n+1:ℝ)) (n+1:ℝ)).indicator (fun _=> 1) u:=by
    intro u
    by_cases hu:u∈Icc (-(n+1:ℝ)) (n+1:ℝ)
    · rw [scalarStrip,indicator_of_mem hu,indicator_of_mem hu];simp
    · rw [scalarStrip,indicator_of_notMem hu,indicator_of_notMem hu];simp [Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Icc]
  congr 1
  ring

/-- The remote transverse faces disappear in the rescaled strip interior. -/
lemma scalarStrip_heat_limit (v:ℝ≥0){u:ℝ}(hu:u∈Ioo (-1:ℝ) 1):
    Tendsto (fun n:ℕ=> scalarHeat v (scalarStrip n) ((n+1:ℝ)*u)) atTop (𝓝 1):=by
  unfold scalarHeat
  have h:=tendsto_integral_of_dominated_convergence (μ:=gaussianReal 0 v)
    (F:=fun n z=> scalarStrip n ((n+1:ℝ)*u-z)) (f:=fun _=> (1:ℂ)) (fun _=> (1:ℝ))
    (fun n=> ((scalarStrip_measurable n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun n=> Eventually.of_forall fun z=> scalarStrip_bound _ _)
    (Eventually.of_forall fun z=> ?_ )
  · simpa using h
  · have hδ:0 < 1-|u|:=sub_pos.mpr (abs_lt.mpr hu)
    obtain ⟨N,hN⟩:=exists_nat_gt (|z|/(1-|u|))
    have hE:∀ᶠ n:ℕ in atTop,scalarStrip n ((n+1:ℝ)*u-z)=1:=by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnR:(N:ℝ) ≤ n:=by exact_mod_cast hn
      have hh:|z| ≤ (n+1:ℝ)*(1-|u|):=by
        have H:|z| < (N:ℝ)*(1-|u|):=(div_lt_iff₀ hδ).mp hN
        exact H.le.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
      have hA:|((n+1:ℝ)*u-z)| ≤ n+1:=by
        calc
          _ ≤ |(n+1:ℝ)*u|+|z|:=abs_sub _ _
          _ ≤ (n+1:ℝ)*|u|+(n+1:ℝ)*(1-|u|):=by rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ) ≤ n+1)];gcongr
          _=_:=by ring
      exact indicator_of_mem (show (n+1:ℝ)*u-z∈Icc (-(n+1:ℝ)) (n+1:ℝ) from abs_le.mp hA) _
    exact tendsto_const_nhds.congr' (show (fun _ : ℕ=>(1:ℂ)) =ᶠ[atTop] _ from hE.mono (fun _ h=>h.symm))

lemma planeStrip_input {f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f)(n:ℕ):
    Integrable (fun x:Plane=> f (x 0)*scalarStrip n (x 1)):=by
  change Integrable ((fun z:ℝ×ℝ=> f z.1*scalarStrip n z.2)∘planeProdEquiv)
  exact (planeProdEquiv_preserving.integrable_comp_emb planeProdEquiv.measurableEmbedding).2
    (hi.mul_prod (scalarStrip_integrable n))
lemma planeStrip_input_moment {f:ℝ → ℂ}(hf:Measurable f)(n:ℕ){p:ℝ}(hp:0 < p):
    (∫⁻x:Plane,ENNReal.ofReal (‖f (x 0)*scalarStrip n (x 1)‖^p))=
      (∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal (2*(n+1:ℝ)):=by
  change (∫⁻x:Plane,(fun z:ℝ×ℝ=> ENNReal.ofReal (‖f z.1*scalarStrip n z.2‖^p)) (planeProdEquiv x))=_
  have hmeas:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (‖f z.1*scalarStrip n z.2‖^p)):=(((hf.comp measurable_fst).mul ((scalarStrip_measurable n).comp measurable_snd)).norm.pow_const p).ennreal_ofReal
  have hEq:=planeProdEquiv_preserving.lintegral_comp hmeas
  rw [hEq]
  simp_rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  change (∫⁻b:ℝ×ℝ,ENNReal.ofReal (‖f b.1‖^p)*ENNReal.ofReal (‖scalarStrip n b.2‖^p) ∂(volume:Measure ℝ).prod volume)=_
  rw [lintegral_prod_mul (hf.norm.pow_const p).ennreal_ofReal.aemeasurable
    ((scalarStrip_measurable n).norm.pow_const p).ennreal_ofReal.aemeasurable,scalarStrip_moment n hp]

lemma transverse_scale_lintegral {F:ℝ×ℝ → ℝ≥0∞}(hF:Measurable F){r:ℝ}(hr:0 < r):
    (∫⁻z:ℝ×ℝ,F (z.1,r*z.2))=ENNReal.ofReal r⁻¹*(∫⁻z:ℝ×ℝ,F z):=by
  change (∫⁻z:ℝ×ℝ,F (z.1,r*z.2) ∂(volume:Measure ℝ).prod volume)=ENNReal.ofReal r⁻¹*(∫⁻z:ℝ×ℝ,F z ∂(volume:Measure ℝ).prod volume)
  have hm:Measurable (fun z:ℝ×ℝ=>F (z.1,r*z.2)):=hF.comp (measurable_fst.prodMk (measurable_snd.const_mul r))
  rw [lintegral_prod (fun z:ℝ×ℝ=>F (z.1,r*z.2)) hm.aemeasurable,lintegral_prod F hF.aemeasurable]
  have he:∀x:ℝ,(∫⁻u:ℝ,F (x,r*u))=ENNReal.ofReal r⁻¹*(∫⁻u:ℝ,F (x,u)):=by
    intro x
    have hm:Measurable (fun u:ℝ=>F (x,u)):=hF.comp (measurable_const.prodMk measurable_id)
    have hm2:Measurable (fun u:ℝ=>r*u):=measurable_const.mul measurable_id
    rw [←lintegral_map hm hm2,Real.map_volume_mul_left hr.ne',
      lintegral_smul_measure,abs_of_pos (inv_pos.mpr hr),smul_eq_mul]
  simp_rw [he]
  rw [lintegral_const_mul _ hF.lintegral_prod_right']

/-- Actual scalar Gaussian square bound by transverse-strip transfer.
The constant is inherited unchanged from the fully proved planar Gaussian
martingale square bound. No scalar LP theorem is assumed. -/
theorem scalar_heat_monotone_square_Lp {N:ℕ}(t:Time N → ℝ≥0)(ht:Monotone t)
    {f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f){M p:ℝ}(hM:∀x,‖f x‖ ≤ M)(hp:1 < p):
    (∫⁻x,squareMoment (fun i:Fin N=> scalarHeat (t i.succ) f x-scalarHeat (t i.castSucc) f x) p) ≤ 
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let F:ℕ → Plane → ℂ:=fun n x=> f (x 0)*scalarStrip n (x 1)
  let B:ℕ → Plane → ℝ≥0∞:=fun n x=> squareMoment
    (fun i:Fin N=> heatConvolution (t i.succ) (F n) x-heatConvolution (t i.castSucc) (F n) x) p
  let G:ℝ → ℝ≥0∞:=fun x=> squareMoment (fun i:Fin N=> scalarHeat (t i.succ) f x-scalarHeat (t i.castSucc) f x) p
  let I:=Ioo (-1:ℝ) 1
  let H:ℕ → ℝ×ℝ → ℝ≥0∞:=fun n z=> (Set.univ ×ˢ I).indicator
    (fun z:ℝ×ℝ=> B n (gaussianCoords (z.1,(n+1:ℝ)*z.2))) z
  have hmF:∀n,Measurable (F n):=fun n=> (hf.comp (measurable_fst.comp planeProdEquiv.measurable)).mul
    ((scalarStrip_measurable n).comp (measurable_snd.comp planeProdEquiv.measurable))
  have hMF:∀n x,‖F n x‖ ≤ M:=by
    intro n x
    unfold F
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (scalarStrip_bound n _) (norm_nonneg _)).trans_eq (mul_one _) |>.trans (hM _)
  have hmB:∀n,Measurable (B n):=fun n=> squareMoment_measurable _
    (fun i=> (heatConvolution_measurable_actual _ (hmF n)).sub (heatConvolution_measurable_actual _ (hmF n))) _
  have hmG:Measurable G:=squareMoment_measurable _
    (fun i=> (scalarHeat_measurable _ hf).sub (scalarHeat_measurable _ hf)) _
  have hmH:∀n,Measurable (H n):=fun n=> ((hmB n).comp (gaussianCoords_measurable.comp
    (measurable_fst.prodMk (measurable_snd.const_mul _)))).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  have hLim:∀z:ℝ×ℝ,Tendsto (fun n=> H n z) atTop (𝓝 ((Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z)):=by
    intro z
    by_cases hz:z∈Set.univ ×ˢ I
    · simp only [H,indicator_of_mem hz]
      have he:∀v:ℝ≥0,Tendsto (fun n:ℕ=> heatConvolution v (F n) (gaussianCoords (z.1,(n+1:ℝ)*z.2))) atTop (𝓝 (scalarHeat v f z.1)):=by
        intro v
        have hT:∀n,heatConvolution v (F n) (gaussianCoords (z.1,(n+1:ℝ)*z.2))=
          scalarHeat v f z.1*scalarHeat v (scalarStrip n) ((n+1:ℝ)*z.2):=
          fun n=> scalarHeat_product v hf (scalarStrip_measurable n) _
        simp_rw [hT]
        simpa using tendsto_const_nhds.mul (scalarStrip_heat_limit v hz.2)
      unfold B G squareMoment
      exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (tendsto_finsetSum _ (fun i _=> 
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((he (t i.succ)).sub (he (t i.castSucc))).norm.pow 2)))
    · simp only [H,indicator_of_notMem hz]
      exact tendsto_const_nhds
  let C:=2*2^(p/2)*heatAdaptiveLpC p
  let E:=∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^p)
  have hPay:∀n,(∫⁻z,H n z) ≤ 2*(C*E):=by
    intro n
    have hB:=actual_complex_heat_monotone_square_Lp t ht (hmF n) (planeStrip_input hf hi n) (hMF n) hp
    change (∫⁻x,B n x) ≤ C*(∫⁻x:Plane,ENNReal.ofReal (‖F n x‖^p)) at hB
    rw [planeStrip_input_moment hf n (by linarith)] at hB
    have hpos:0 < (n+1:ℝ):=by positivity
    calc
      _ ≤ ∫⁻z:ℝ×ℝ,B n (gaussianCoords (z.1,(n+1:ℝ)*z.2)):=by
        apply lintegral_mono
        intro z
        by_cases hz:z∈Set.univ ×ˢ I
        · simp only [H,indicator_of_mem hz];exact le_rfl
        · simp only [H,indicator_of_notMem hz];exact bot_le
      _=ENNReal.ofReal (n+1:ℝ)⁻¹*(∫⁻x:Plane,B n x):=by
        have hm:Measurable (fun z:ℝ×ℝ=>B n (gaussianCoords z)):=(hmB n).comp gaussianCoords_measurable
        rw [transverse_scale_lintegral hm hpos,gaussianCoords_preserving.lintegral_comp (hmB n)]
      _ ≤ ENNReal.ofReal (n+1:ℝ)⁻¹*(C*(E*ENNReal.ofReal (2*(n+1:ℝ)))):=mul_le_mul_right hB _
      _=2*(C*E):=by
        rw [ENNReal.ofReal_mul (by norm_num:0 ≤ (2:ℝ)),ENNReal.ofReal_ofNat]
        rw [show ENNReal.ofReal (n+1:ℝ)⁻¹*(C*(E*(2*ENNReal.ofReal (n+1:ℝ))))=
          (ENNReal.ofReal (n+1:ℝ)⁻¹*ENNReal.ofReal (n+1:ℝ))*(2*(C*E)) by ring,
          ←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne',ENNReal.ofReal_one,one_mul]
  have hFat:=lintegral_liminf_le (μ:=(volume:Measure (ℝ×ℝ))) (u:=atTop) hmH
  have heLim:∀z:ℝ×ℝ,liminf (fun n=> H n z) atTop=(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z:=fun z=> (hLim z).liminf_eq
  simp_rw [heLim] at hFat
  have hUpper:liminf (fun n=> ∫⁻z,H n z) atTop ≤ 2*(C*E):=
    liminf_le_of_le (by isBoundedDefault) (fun b hb=>by
      obtain ⟨n,hn⟩:=hb.exists
      exact hn.trans (hPay n))
  have hProd:(∫⁻z:ℝ×ℝ,(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z)=
      (∫⁻x,G x)*2:=by
    have he:∀z:ℝ×ℝ,(Set.univ ×ˢ I).indicator (fun z:ℝ×ℝ=> G z.1) z=
        G z.1*(I.indicator (fun _=> (1:ℝ≥0∞)) z.2):=by
      intro z
      by_cases hz:z.2∈I  <;>  simp [hz]
    simp_rw [he]
    change (∫⁻z:ℝ×ℝ,G z.1*(I.indicator (fun _=>(1:ℝ≥0∞)) z.2) ∂(volume:Measure ℝ).prod volume)=_
    rw [lintegral_prod_mul hmG.aemeasurable (measurable_const.indicator measurableSet_Ioo).aemeasurable,
      lintegral_indicator measurableSet_Ioo,lintegral_const,one_mul,Measure.restrict_apply_univ]
    congr 1
    change volume (Ioo (-1:ℝ) 1)=_
    rw [Real.volume_Ioo]
    norm_num
  rw [hProd] at hFat
  apply (ENNReal.mul_le_mul_iff_left (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num)).1
  change (∫⁻x,G x)*2 ≤ (C*E)*2
  rw [mul_comm (C*E) 2]
  exact hFat.trans hUpper

end
end Directional

end

/-! ## Directional.GaussianRandomizer -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I]

def realGaussianProduct (I:Type*)[Fintype I]:Measure (I → ℝ):=
  Measure.pi (fun _=> gaussianReal 0 1)
instance realGaussianProduct_isProbability : IsProbabilityMeasure (realGaussianProduct I):=by
  unfold realGaussianProduct
  infer_instance

def realRandomSum (a:I → ℝ)(z:I → ℝ):ℝ:=∑i,a i*z i
lemma realRandomSum_measurable (a:I → ℝ):Measurable (realRandomSum a):=
  Finset.univ.measurable_sum (fun i _=> measurable_const.mul (measurable_pi_apply i))

def realRandomVariance (a:I → ℝ):ℝ≥0:=⟨∑i,(a i)^2,Finset.sum_nonneg fun i _=> sq_nonneg _⟩

/-- Actual law of the weighted Gaussian sum with independent coordinates. -/
theorem realRandomSum_law (a:I → ℝ):
    Measure.map (realRandomSum a) (realGaussianProduct I)=gaussianReal 0 (realRandomVariance a):=by
  let μ:=realGaussianProduct I
  haveI : IsProbabilityMeasure (Measure.map (realRandomSum a) μ):=
    (Measure.isProbabilityMeasure_map_iff (realRandomSum_measurable a).aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply,integral_map (realRandomSum_measurable a).aemeasurable (by fun_prop),charFun_gaussianReal]
  have hE:∀z:I → ℝ,cexp (↑⟪realRandomSum a z,ξ⟫*Complex.I)=
      ∏i: I,cexp (↑(z i*(a i*ξ))*Complex.I):=by
    intro z
    rw [RCLike.inner_apply',RCLike.conj_to_real]
    unfold realRandomSum
    push_cast
    rw [Finset.sum_mul,Finset.sum_mul,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    push_cast
    ring
  -- The index type I and the imaginary unit are written separately.
  simp_rw [hE]
  change (∫z:I → ℝ,∏i: I,cexp (↑(z i*(a i*ξ))*Complex.I) ∂Measure.pi (fun _ : I=> gaussianReal 0 1))=_
  rw [integral_fintype_prod_eq_prod (fun i x=> cexp (↑(x*(a i*ξ))*Complex.I))]
  have hF:∀i:I,(∫x:ℝ,cexp (↑(x*(a i*ξ))*Complex.I) ∂gaussianReal 0 1)=
      cexp (-(a i*ξ:ℝ)^2/2):=by
    intro i
    have h:=charFun_gaussianReal (μ:=0) (v:=1) (a i*ξ)
    rw [charFun_apply] at h
    simp only [RCLike.inner_apply',RCLike.conj_to_real,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,
      Complex.ofReal_one,one_mul,Complex.ofReal_mul,Complex.ofReal_pow] at h ⊢
    convert h using 1 <;> ring
  simp_rw [hF,←Complex.exp_sum]
  congr 1
  have hv : (realRandomVariance a : ℝ) = ∑i, (a i)^2 := rfl
  rw [hv]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  push_cast
  simp_rw [mul_pow]
  calc
    _=∑i:I,-((a i:ℂ)^2)*(ξ:ℂ)^2/2:=by apply Finset.sum_congr rfl;intro i hi;ring
    _= -((∑i:I,(a i:ℂ)^2)*(ξ:ℂ)^2/2):=by
      rw [←Finset.sum_div,←Finset.sum_mul,Finset.sum_neg_distrib];ring

def gaussianRealMoment (p:ℝ):ℝ≥0∞:=∫⁻x:ℝ,ENNReal.ofReal (|x|^p) ∂gaussianReal 0 1
lemma gaussianRealMoment_finite {p:ℝ}(hp:0 < p):gaussianRealMoment p≠⊤:=by
  have hm:=memLp_id_gaussianReal (μ:=0) (v:=1) (⟨p,hp.le⟩:ℝ≥0)
  let q:ℝ≥0:=⟨p,hp.le⟩
  have hq:q≠0:=by
    intro h
    have he: (q:ℝ)=0:=by rw [h];rfl
    exact hp.ne' he
  have h0:(q:ℝ≥0∞)≠0:=ENNReal.coe_ne_zero.mpr hq
  have h:=lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ENNReal.coe_ne_top ((memLp_iff_eLpNorm_of_ne_zero h0).mp hm)
  change (∫⁻x:ℝ,‖id x‖ₑ^p ∂gaussianReal 0 1)<⊤ at h
  have hE:∀x:ℝ,‖id x‖ₑ^p=ENNReal.ofReal (|x|^p):=fun x=>by
    rw [←ofReal_norm,id_eq,Real.norm_eq_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [hE] at h
  exact h.ne
lemma gaussianRealMoment_pos {p:ℝ}(hp:0 < p):0 < gaussianRealMoment p:=by
  by_contra! h
  have h0:gaussianRealMoment p=0:=le_antisymm h bot_le
  unfold gaussianRealMoment at h0
  have he:= (lintegral_eq_zero_iff' ((measurable_id.abs.pow_const p).ennreal_ofReal.aemeasurable)).mp h0
  have he':∀ᵐx:ℝ ∂gaussianReal 0 1,x=0:=by
    filter_upwards [he] with x hx
    have H:|x|^p ≤ 0:=ENNReal.ofReal_eq_zero.mp hx
    by_contra hn
    exact not_le_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr hn) p) H
  have hn:∀ᵐx:ℝ ∂gaussianReal 0 1,x≠0:=
    (gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0)≠0)).ae_le (ae_iff.mpr (by simp))
  have hFalse:∀ᵐx:ℝ ∂gaussianReal 0 1,False:=he'.and hn |>.mono (fun _ h=> h.2 h.1)
  have H:gaussianReal 0 1=0:=by simpa using hFalse
  exact (NeZero.ne _ H)

/-- Exact real Gaussian Khintchine moment (no dimension or cardinality loss). -/
theorem realRandomSum_moment {p:ℝ}(hp:0 < p)(a:I → ℝ):
    (∫⁻z,ENNReal.ofReal (|realRandomSum a z|^p) ∂realGaussianProduct I)=
      gaussianRealMoment p*ENNReal.ofReal ((∑i,(a i)^2)^(p/2)):=by
  let v:=realRandomVariance a
  let c:=Real.sqrt (v:ℝ)
  have hc:0 ≤ c:=Real.sqrt_nonneg _
  have hc2:c^2=(v:ℝ):=Real.sq_sqrt v.coe_nonneg
  have hmap:Measure.map (fun x:ℝ=> x*c) (gaussianReal 0 1)=gaussianReal 0 v:=by
    rw [gaussianReal_map_mul_const,mul_zero,mul_one]
    congr 1
    apply NNReal.coe_injective
    exact hc2
  have hm:Measurable (fun x:ℝ=> ENNReal.ofReal (|x|^p)):=measurable_id.abs.pow_const _ |>.ennreal_ofReal
  rw [←lintegral_map hm (realRandomSum_measurable a),realRandomSum_law,←hmap,
    lintegral_map hm (show Measurable (fun x:ℝ=>x*c) from measurable_id.mul_const c)]
  simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow (abs_nonneg _) hc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [lintegral_mul_const _ hm]
  have he:c^p=(∑i,(a i)^2)^(p/2):=by
    rw [show c=(v:ℝ)^(1/2:ℝ) from Real.sqrt_eq_rpow _,←Real.rpow_mul v.coe_nonneg]
    congr 1
    ring
  rw [he,gaussianRealMoment]

end
end Directional

end

/-! ## Directional.GaussianMatrixMoment -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {I J:Type*}[Fintype I][Fintype J]

def gaussianMatrixPoint (a:J → I → ℝ)(z:I → ℝ):ℝ:=∑j,(realRandomSum (a j) z)^2
def gaussianMatrixVariance (a:J → I → ℝ):ℝ:=∑j,∑i,(a j i)^2
def gaussianMatrixMoment (a:J → I → ℝ)(p:ℝ):ℝ≥0∞:=
  ∫⁻z,ENNReal.ofReal ((gaussianMatrixPoint a z)^(p/2)) ∂realGaussianProduct I
lemma gaussianMatrixPoint_nonneg (a:J → I → ℝ)(z:I → ℝ):0 ≤ gaussianMatrixPoint a z:=
  Finset.sum_nonneg fun _ _=> sq_nonneg _
lemma gaussianMatrixVariance_nonneg (a:J → I → ℝ):0 ≤ gaussianMatrixVariance a:=
  Finset.sum_nonneg fun _ _=> Finset.sum_nonneg fun _ _=> sq_nonneg _
lemma gaussianMatrixPoint_measurable (a:J → I → ℝ):Measurable (gaussianMatrixPoint a):=
  Finset.univ.measurable_sum (fun j _=> (realRandomSum_measurable (a j)).pow_const 2)

lemma gaussian_row_sq_moment {p:ℝ}(hp:0 < p)(a:I → ℝ):
    (∫⁻z,ENNReal.ofReal (((realRandomSum a z)^2)^(p/2)) ∂realGaussianProduct I)=
      gaussianRealMoment p*ENNReal.ofReal ((∑i,(a i)^2)^(p/2)):=by
  have he:∀z:I → ℝ,((realRandomSum a z)^2)^(p/2)=|realRandomSum a z|^p:=by
    intro z
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  simp_rw [he]
  exact realRandomSum_moment hp a

lemma gaussianMatrix_second (a:J → I → ℝ):
    (∫⁻z,ENNReal.ofReal (gaussianMatrixPoint a z) ∂realGaussianProduct I)=
      gaussianRealMoment 2*ENNReal.ofReal (gaussianMatrixVariance a):=by
  unfold gaussianMatrixPoint gaussianMatrixVariance
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _=> sq_nonneg _)]
  rw [lintegral_finsetSum _ (fun j _=> ((realRandomSum_measurable (a j)).pow_const 2).ennreal_ofReal)]
  have he:∀j:J,(∫⁻z,ENNReal.ofReal ((realRandomSum (a j) z)^2) ∂realGaussianProduct I)=
      gaussianRealMoment 2*ENNReal.ofReal (∑i,(a j i)^2):=by
    intro j
    simpa using gaussian_row_sq_moment (p:=2) (by norm_num) (a j)
  simp_rw [he,←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=> Finset.sum_nonneg (fun i _=> sq_nonneg _))]
  
lemma gaussianMatrix_zero_row (a:I → ℝ)(ha:∑i,(a i)^2=0)(z:I → ℝ):realRandomSum a z=0:=by
  have h:∀i:I,a i=0:=by
    intro i
    have hi: (a i)^2 ≤ ∑i,(a i)^2:=Finset.single_le_sum (fun j _=> sq_nonneg (a j)) (Finset.mem_univ i)
    rw [ha] at hi
    nlinarith
  simp [realRandomSum,h]

/-- The true finite Gaussian Hilbert-vector moment. The estimates use
normalized row-variance Jensen and the probability second moment. -/
theorem gaussianMatrix_moment_bounds {p:ℝ}(hp:0 < p)(a:J → I → ℝ):
    min (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))*
      ENNReal.ofReal ((gaussianMatrixVariance a)^(p/2))
       ≤  gaussianMatrixMoment a p ∧
    gaussianMatrixMoment a p  ≤ 
      max (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))*
      ENNReal.ofReal ((gaussianMatrixVariance a)^(p/2)):=by
  let r:=p/2
  let S:=gaussianMatrixVariance a
  let B:J → ℝ:=fun j=> ∑i,(a j i)^2
  let Y:=fun j z=> (realRandomSum (a j) z)^2
  let ν:=realGaussianProduct I
  have hr:0 < r:=by unfold r;linarith
  have hB:∀j,0 ≤ B j:=fun j=> Finset.sum_nonneg (fun _ _=> sq_nonneg _)
  have hS:0 ≤ S:=gaussianMatrixVariance_nonneg a
  have hsum:∑j,B j=S:=rfl
  have hY:∀j z,0 ≤ Y j z:=fun _ _=> sq_nonneg _
  have hY0:∀j,B j=0 → ∀z,Y j z=0:=by
    intro j hj z
    unfold Y
    rw [gaussianMatrix_zero_row (a j) hj z,zero_pow (by norm_num:2≠0)]
  by_cases hS0:S=0
  · have hB0:∀j,B j=0:=by
      intro j
      have H:B j ≤ S:=hsum ▸ Finset.single_le_sum (fun j _=> hB j) (mem_univ j)
      exact le_antisymm (H.trans_eq hS0) (hB j)
    have hY0':∀z,gaussianMatrixPoint a z=0:=by intro z;unfold gaussianMatrixPoint;exact Finset.sum_eq_zero fun j _=> hY0 j (hB0 j) z
    unfold gaussianMatrixMoment
    simp only [hY0',show p/2=r from rfl,Real.zero_rpow hr.ne',ENNReal.ofReal_zero,lintegral_zero]
    change min _ _*ENNReal.ofReal (S^r)  ≤  0 ∧ 0 ≤ max _ _*ENNReal.ofReal (S^r)
    simp [hS0,Real.zero_rpow hr.ne']
  have hSp:0 < S:=lt_of_le_of_ne hS (Ne.symm hS0)
  let w:=fun j=> B j/S
  let q:=fun j z=> Y j z/B j
  have hw:∀j,0 ≤ w j:=fun j=> div_nonneg (hB j) hS
  have hq:∀j z,0 ≤ q j z:=fun j z=> div_nonneg (hY j z) (hB j)
  have hwSum:∑j,w j=1:=by
    unfold w
    rw [←Finset.sum_div,hsum,div_self hS0]
  have he:∀z,∑j,w j*q j z=gaussianMatrixPoint a z/S:=by
    intro z
    unfold w q gaussianMatrixPoint
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:B j=0
    · simp [h,hY0 j h z,Y]
    · change B j/S*(Y j z/B j)=Y j z/S
      field_simp [h,hS0] <;> ring
  let H:=fun z=> ENNReal.ofReal (S^r)*∑j,ENNReal.ofReal (w j)*ENNReal.ofReal ((q j z)^r)
  have hmQ:∀j,Measurable (q j):=fun j=> ((realRandomSum_measurable (a j)).pow_const 2).div_const (B j)
  have hmY:∀j,Measurable (Y j):=fun j=> (realRandomSum_measurable (a j)).pow_const 2
  have hmH:Measurable H:=measurable_const.mul (Finset.univ.measurable_sum
    (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal)))
  have hInt:∀j,(∫⁻z,ENNReal.ofReal (w j)*ENNReal.ofReal ((q j z)^r) ∂ν)=
      ENNReal.ofReal (w j)*gaussianRealMoment p:=by
    intro j
    by_cases h:B j=0
    · simp [w,h]
    have hpB:0 < B j:=lt_of_le_of_ne (hB j) (Ne.symm h)
    have hQ:∀z,ENNReal.ofReal ((q j z)^r)=
        ENNReal.ofReal ((Y j z)^r)*ENNReal.ofReal ((B j)^r)⁻¹:=by
      intro z
      unfold q
      rw [Real.div_rpow (hY j z) (hB j),div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (hY j z) _)]
    simp_rw [hQ]
    rw [lintegral_const_mul _ (((hmY j).pow_const r).ennreal_ofReal.mul_const _),lintegral_mul_const _ (((hmY j).pow_const r).ennreal_ofReal)]
    have hJ:=gaussian_row_sq_moment hp (a j)
    change (∫⁻z,ENNReal.ofReal ((Y j z)^r) ∂ν)=gaussianRealMoment p*ENNReal.ofReal ((B j)^r) at hJ
    rw [hJ]
    have hInv:ENNReal.ofReal ((B j)^r)*ENNReal.ofReal ((B j)^r)⁻¹=1:=by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hpB.le _),mul_inv_cancel₀ (Real.rpow_pos_of_pos hpB _).ne',ENNReal.ofReal_one]
    rw [mul_assoc (gaussianRealMoment p),hInv,mul_one]
  have hIntH:(∫⁻z,H z ∂ν)=ENNReal.ofReal (S^r)*gaussianRealMoment p:=by
    unfold H
    rw [lintegral_const_mul _ (f:=fun z=>∑j,ENNReal.ofReal (w j)*ENNReal.ofReal (q j z^r)) (Finset.univ.measurable_sum (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal))),
      lintegral_finsetSum (f:=fun j z=>ENNReal.ofReal (w j)*ENNReal.ofReal (q j z^r)) _ (fun j _=> measurable_const.mul (((hmQ j).pow_const r).ennreal_ofReal))]
    simp_rw [hInt]
    rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun j _=> hw j),hwSum,ENNReal.ofReal_one,one_mul]
  have hLeft:∀z,ENNReal.ofReal (S^r)*ENNReal.ofReal ((∑j,w j*q j z)^r)=
      ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=by
    intro z
    rw [he,←ENNReal.ofReal_mul (Real.rpow_nonneg hS _),←Real.mul_rpow hS (div_nonneg (gaussianMatrixPoint_nonneg a z) hS)]
    congr 2
    field_simp [hS0]
  have hRight:∀z,ENNReal.ofReal (S^r)*ENNReal.ofReal (∑j,w j*(q j z)^r)=H z:=by
    intro z
    unfold H
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=> mul_nonneg (hw j) (Real.rpow_nonneg (hq j z) _))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [ENNReal.ofReal_mul (hw j)]
  let Z:=fun z:I → ℝ=> ENNReal.ofReal (gaussianMatrixPoint a z)
  have hmZ:Measurable Z:=(gaussianMatrixPoint_measurable a).ennreal_ofReal
  have hIntZ:(∫⁻z,Z z ∂ν)=gaussianRealMoment 2*ENNReal.ofReal S:=gaussianMatrix_second a
  have hPow:∀z,Z z^r=ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=
    fun z=> ENNReal.ofReal_rpow_of_nonneg (gaussianMatrixPoint_nonneg a z) hr.le
  have hPowInt:(∫⁻z,Z z^r ∂ν)=gaussianMatrixMoment a p:=by
    simp_rw [hPow];rfl
  have hSecondPow:(∫⁻z,Z z ∂ν)^r=(gaussianRealMoment 2)^r*ENNReal.ofReal (S^r):=by
    rw [hIntZ,ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.ofReal_rpow_of_nonneg hS hr.le]
  by_cases hR:1 ≤ r
  · have hJ:∀z,ENNReal.ofReal ((gaussianMatrixPoint a z)^r) ≤ H z:=by
      intro z
      have h:((∑j,w j*q j z)^r) ≤ ∑j,w j*(q j z)^r:=
        (convexOn_rpow hR).map_sum_le (fun j _=> hw j) hwSum (fun j _=> hq j z)
      have hpw:=mul_le_mul_right (ENNReal.ofReal_le_ofReal h) (ENNReal.ofReal (S^r))
      rw [hLeft,hRight] at hpw
      exact hpw
    have hU:gaussianMatrixMoment a p ≤ gaussianRealMoment p*ENNReal.ofReal (S^r):=by
      unfold gaussianMatrixMoment
      exact (lintegral_mono hJ).trans_eq (hIntH.trans (mul_comm _ _))
    have hL:((gaussianRealMoment 2)^r)*ENNReal.ofReal (S^r) ≤ gaussianMatrixMoment a p:=by
      have h:=lintegral_prob_power_le ν Z hmZ hR
      rwa [hSecondPow,hPowInt] at h
    exact ⟨(mul_le_mul_left (min_le_right _ _) _).trans hL,hU.trans (mul_le_mul_left (le_max_left _ _) _)⟩
  · have hr1:r ≤ 1:=le_of_not_ge hR
    have hJ:∀z,H z ≤ ENNReal.ofReal ((gaussianMatrixPoint a z)^r):=by
      intro z
      have h:(∑j,w j*(q j z)^r) ≤ ((∑j,w j*q j z)^r):=
        (Real.concaveOn_rpow hr.le hr1).le_map_sum (fun j _=> hw j) hwSum (fun j _=> hq j z)
      have hpw:=mul_le_mul_right (ENNReal.ofReal_le_ofReal h) (ENNReal.ofReal (S^r))
      rwa [hRight,hLeft] at hpw
    have hL:gaussianRealMoment p*ENNReal.ofReal (S^r) ≤ gaussianMatrixMoment a p:=by
      unfold gaussianMatrixMoment
      exact ((mul_comm _ _).trans hIntH.symm).le.trans (lintegral_mono hJ)
    have hU:gaussianMatrixMoment a p ≤ (gaussianRealMoment 2)^r*ENNReal.ofReal (S^r):=by
      have h1:1 ≤ 1/r:=(le_div_iff₀ hr).2 (by simpa using hr1)
      have h:=lintegral_prob_power_le ν (fun z=> Z z^r) (hmZ.pow_const _) h1
      simp_rw [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp [hr.ne'],ENNReal.rpow_one] at h
      have h':=ENNReal.rpow_le_rpow h hr.le
      rw [←ENNReal.rpow_mul,show 1/r*r=1 by field_simp [hr.ne'],ENNReal.rpow_one,hSecondPow,hPowInt] at h'
      exact h'
    exact ⟨(mul_le_mul_left (min_le_left _ _) _).trans hL,hU.trans (mul_le_mul_left (le_max_right _ _) _)⟩

end
end Directional

end

/-! ## Directional.GaussianVectorization -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {I J X Y:Type*}[Fintype I][Fintype J]

def randomComplex (a:I → ℂ)(z:I → ℝ):ℂ:=∑i,(z i:ℂ)*a i
lemma randomComplex_measurable (a:I → ℂ):Measurable (randomComplex a):=
  Finset.univ.measurable_sum (fun i _=> (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul_const (a i))
lemma randomComplex_re (a:I → ℂ)(z:I → ℝ):(randomComplex a z).re=realRandomSum (fun i=> (a i).re) z:=by
  unfold randomComplex realRandomSum
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
lemma randomComplex_im (a:I → ℂ)(z:I → ℝ):(randomComplex a z).im=realRandomSum (fun i=> (a i).im) z:=by
  unfold randomComplex realRandomSum
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_comm]

def gaussianLower (p:ℝ):ℝ≥0∞:=min (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))
def gaussianUpper (p:ℝ):ℝ≥0∞:=max (gaussianRealMoment p) ((gaussianRealMoment 2)^(p/2))
lemma gaussianLower_pos {p:ℝ}(hp:0 < p):0 < gaussianLower p:=by
  unfold gaussianLower
  exact lt_min (gaussianRealMoment_pos hp) (ENNReal.rpow_pos (gaussianRealMoment_pos (p:=2) (by norm_num))
    (gaussianRealMoment_finite (by norm_num)))
lemma gaussianLower_finite {p:ℝ}(hp:0 < p):gaussianLower p≠⊤:=
  ne_top_of_le_ne_top (gaussianRealMoment_finite hp) (min_le_left _ _)
lemma gaussianUpper_finite {p:ℝ}(hp:0 < p):gaussianUpper p≠⊤:=by
  unfold gaussianUpper
  exact max_lt (lt_top_iff_ne_top.mpr (gaussianRealMoment_finite hp)) (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (gaussianRealMoment_finite (by norm_num)))) |>.ne

theorem complexGaussian_matrix_moment {p:ℝ}(hp:0 < p)(a:J → I → ℂ):
    gaussianLower p*(∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2) ≤ 
      (∫⁻z,squareMoment (fun j=> randomComplex (a j) z) p ∂realGaussianProduct I) ∧
    (∫⁻z,squareMoment (fun j=> randomComplex (a j) z) p ∂realGaussianProduct I) ≤ 
      gaussianUpper p*(∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2):=by
  let b:J×Bool → I → ℝ:=fun j i=> if j.2 then (a j.1 i).re else (a j.1 i).im
  have hPt:∀z,gaussianMatrixPoint b z=∑j,‖randomComplex (a j) z‖^2:=by
    intro z
    unfold gaussianMatrixPoint
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [b,Bool.false_eq_true,if_false,if_true,←randomComplex_im,←randomComplex_re,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hVar:gaussianMatrixVariance b=∑j,∑i,‖a j i‖^2:=by
    unfold gaussianMatrixVariance
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [b,Bool.false_eq_true,if_false,if_true,←Finset.sum_add_distrib,
      ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hePt:∀z,ENNReal.ofReal ((gaussianMatrixPoint b z)^(p/2))=
      squareMoment (fun j=> randomComplex (a j) z) p:=by
    intro z
    unfold squareMoment
    rw [hPt,←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _=> sq_nonneg _) (by linarith),
      ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  have heVar:ENNReal.ofReal ((gaussianMatrixVariance b)^(p/2))=
      (∑j,∑i,ENNReal.ofReal (‖a j i‖^2))^(p/2):=by
    rw [hVar,←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun j _=> Finset.sum_nonneg fun _ _=> sq_nonneg _) (by linarith),
      ENNReal.ofReal_sum_of_nonneg (fun j _=> Finset.sum_nonneg fun _ _=> sq_nonneg _)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=> sq_nonneg _)]
  have h:=gaussianMatrix_moment_bounds hp b
  unfold gaussianMatrixMoment at h
  simp_rw [hePt,heVar] at h
  exact h

lemma complexGaussian_scalar_moment {p:ℝ}(hp:0 < p)(a:I → ℂ):
    gaussianLower p*(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2) ≤ 
      (∫⁻z,ENNReal.ofReal (‖randomComplex a z‖^p) ∂realGaussianProduct I) ∧
    (∫⁻z,ENNReal.ofReal (‖randomComplex a z‖^p) ∂realGaussianProduct I) ≤ 
      gaussianUpper p*(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2):=by
  have h:=complexGaussian_matrix_moment hp (J:=Unit) (fun _=> a)
  unfold squareMoment at h
  simp only [Finset.univ_unique,Finset.sum_singleton] at h
  have he:∀z:I→ℝ,(ENNReal.ofReal (‖randomComplex a z‖^2))^(p/2)=ENNReal.ofReal (‖randomComplex a z‖^p):=by
    intro z
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤ p/2)]
    congr 1
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
    ring
  simp_rw [he] at h
  exact h

lemma randomComplex_joint_measurable {Z:Type*}[MeasurableSpace Z](b:I→Z→ℂ)(hb:∀i,Measurable (b i)):
    Measurable (fun z:(I→ℝ)×Z=>randomComplex (fun i=>b i z.2) z.1):=
  Finset.univ.measurable_sum fun i _=>(Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply i).comp measurable_fst)).mul ((hb i).comp measurable_snd)

/-- Genuine Hilbert-sequence extension of a scalar-to-square estimate.
Only actual scalar bounds and literal finite linearity on the given
inputs are used; independent Gaussian laws, both moment estimates,
and every Fubini exchange have been proved above. -/
theorem actual_gaussian_vectorize [MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[SigmaFinite μ](ν:Measure Y)[SigmaFinite ν]
    {p:ℝ}(hp:1 < p)(C:ℝ≥0∞)(f:I → X → ℂ)(g:I → J → Y → ℂ)
    (hf:∀i,Measurable (f i))(hg:∀i j,Measurable (g i j))
    (hScalar:∀z:I → ℝ,
      (∫⁻y,squareMoment (fun j=> randomComplex (fun i=> g i j y) z) p ∂ν) ≤ 
        C*(∫⁻x,ENNReal.ofReal (‖randomComplex (fun i=> f i x) z‖^p) ∂μ)):
    (∫⁻y,(∑j,∑i,ENNReal.ofReal (‖g i j y‖^2))^(p/2) ∂ν) ≤ 
      (gaussianLower p)⁻¹*C*gaussianUpper p*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2) ∂μ):=by
  let ρ:=realGaussianProduct I
  let F: (I → ℝ)×X → ℝ≥0∞:=fun z=> ENNReal.ofReal (‖randomComplex (fun i=> f i z.2) z.1‖^p)
  let G: (I → ℝ)×Y → ℝ≥0∞:=fun z=> squareMoment (fun j=> randomComplex (fun i=> g i j z.2) z.1) p
  let H:=fun y=> (∑j,∑i,ENNReal.ofReal (‖g i j y‖^2))^(p/2)
  let E:=fun x=> (∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)
  have hmF:Measurable F:=by
    unfold F
    exact ((randomComplex_joint_measurable (Z:=X) f hf).norm.pow_const p).ennreal_ofReal
  have hmG:Measurable G:=by
    unfold G
    exact squareMoment_measurable _ (fun j=>randomComplex_joint_measurable (Z:=Y) (fun i=>g i j) (fun i=>hg i j)) _
  have hmH:Measurable H:=(Finset.univ.measurable_sum (fun j _=> Finset.univ.measurable_sum
    (fun i _=> ((hg i j).norm.pow_const 2).ennreal_ofReal))).pow_const _
  have hmE:Measurable E:=(Finset.univ.measurable_sum (fun i _=> ((hf i).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hLo:∀y,gaussianLower p*H y ≤ ∫⁻z,G (z,y) ∂ρ:=fun y=> 
    (complexGaussian_matrix_moment (by linarith:0 < p) (fun j i=> g i j y)).1
  have hHi:∀x,(∫⁻z,F (z,x) ∂ρ) ≤ gaussianUpper p*E x:=fun x=> 
    (complexGaussian_scalar_moment (by linarith:0 < p) (fun i=> f i x)).2
  have h1:gaussianLower p*(∫⁻y,H y ∂ν) ≤ ∫⁻z,∫⁻y,G (z,y) ∂ν ∂ρ:=by
    rw [←lintegral_const_mul _ hmH,←lintegral_prod _ hmG.aemeasurable,lintegral_prod_symm _ hmG.aemeasurable]
    exact lintegral_mono hLo
  have h2:(∫⁻z,∫⁻x,F (z,x) ∂μ ∂ρ) ≤ gaussianUpper p*(∫⁻x,E x ∂μ):=by
    rw [←lintegral_prod _ hmF.aemeasurable,lintegral_prod_symm _ hmF.aemeasurable,←lintegral_const_mul _ hmE]
    exact lintegral_mono hHi
  have h3:(∫⁻z,∫⁻y,G (z,y) ∂ν ∂ρ) ≤ C*(∫⁻z,∫⁻x,F (z,x) ∂μ ∂ρ):=by
    rw [←lintegral_const_mul _ hmF.lintegral_prod_right']
    exact lintegral_mono hScalar
  have h:=h1.trans (h3.trans (mul_le_mul_right h2 C))
  have hlo0:gaussianLower p≠0:=(gaussianLower_pos (by linarith:0 < p)).ne'
  have hlot:gaussianLower p≠⊤:=gaussianLower_finite (by linarith)
  have h' :=mul_le_mul_right h (gaussianLower p)⁻¹
  rw [←mul_assoc,ENNReal.inv_mul_cancel hlo0 hlot,one_mul] at h'
  exact h'.trans_eq (by ring)

end
end Directional

end

/-! ## Directional.ScalarDyadicHeat -/

@[expose] public section
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def scalarHeatDifference (j:ℤ)(f:ℝ → ℂ)(x:ℝ):ℂ:=
  scalarHeat (heatScale j) f x-scalarHeat (heatScale (j+1)) f x
lemma scalarHeat_eq_shift (v:ℝ≥0)(f:ℝ → ℂ):
    scalarHeat v f=shiftConvolution (gaussianReal 0 v) (fun _=> 1) id f:=by
  funext x
  simp [scalarHeat,shiftConvolution]
lemma scalarHeat_integrable (v:ℝ≥0){f:ℝ → ℂ}(hf:Measurable f)(hi:Integrable f):Integrable (scalarHeat v f):=by
  rw [scalarHeat_eq_shift]
  exact shiftConvolution_integrable _ measurable_const (integrable_const _) measurable_id hf hi

theorem scalar_heatDifference_square_Lp (S:Finset ℤ){g:ℝ → ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}
    (hM:∀x,‖g x‖ ≤ M)(hp:1 < p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j g x‖^2))^(p/2)) ≤ 
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time n → ℝ≥0:=fun i=> heatScale (a+(i.val:ℤ))
    have ht:Monotone t:=fun i j hij=> heatScale_mono (by change a+(i.val:ℤ) ≤ a+(j.val:ℤ);exact add_le_add_right (by exact_mod_cast hij) _)
    have h:=scalar_heat_monotone_square_Lp t ht hmg hg hM hp
    refine (lintegral_mono (fun x=> ?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity:p/2 ≥ 0)
    have he:∀i:Fin n,ENNReal.ofReal (‖scalarHeat (t i.succ) g x-scalarHeat (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖scalarHeatDifference (a+(i.val:ℤ)) g x‖^2):=by
      intro i
      unfold t scalarHeatDifference
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      change ENNReal.ofReal (‖scalarHeat (heatScale (a+((i.val:ℤ)+1))) g x-scalarHeat (heatScale (a+(i.val:ℤ))) g x‖^2)=_
      rw [norm_sub_rev,add_assoc]
    simp_rw [he]
    let e:=fun i:Fin n=> a+(i.val:ℤ)
    have hInject:Function.Injective e:=fun i j h=> Fin.ext (by unfold e at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j g x‖^2)) ≤ ∑i:Fin n,ENNReal.ofReal (‖scalarHeatDifference (e i) g x‖^2)
    rw [←Finset.sum_image (f:=fun j=> ENNReal.ofReal (‖scalarHeatDifference j g x‖^2)) hInject.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=> bot_le)
    intro j hj
    have hja:=Finset.min'_le S j hj
    have hjb:=Finset.le_max' S j hj
    have hej:a+((j-a).toNat:ℤ)=j:=by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hja)];ring
    have hjn:(j-a).toNat < n:=by
      rw [←Int.ofNat_lt,Int.toNat_of_nonneg (sub_nonneg.mpr hja),hn];linarith
    exact Finset.mem_image.mpr ⟨⟨(j-a).toNat,hjn⟩,Finset.mem_univ _,hej⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [ENNReal.zero_rpow_of_pos (show 0 < p/2 by linarith)]

lemma scalarHeatDifference_measurable (j:ℤ){f:ℝ → ℂ}(hf:Measurable f):Measurable (scalarHeatDifference j f):=
  (scalarHeat_measurable _ hf).sub (scalarHeat_measurable _ hf)

lemma scalarHeat_randomComplex {I:Type*}[Fintype I](v:ℝ≥0)(f:I → ℝ → ℂ)(hf:∀i,Measurable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M)(z:I → ℝ)(x:ℝ):
    scalarHeat v (fun y=> randomComplex (fun i=> f i y) z) x=
      randomComplex (fun i=> scalarHeat v (f i) x) z:=by
  have hi:∀i,Integrable (fun s:ℝ=> f i (x-s)) (gaussianReal 0 v):=by
    intro i
    obtain ⟨M,hM⟩:=hB i
    exact (integrable_const M).mono' (((hf i).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun _=> hM _)
  unfold scalarHeat randomComplex
  rw [integral_finsetSum _ (fun i _=> (hi i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi'
  exact integral_const_mul _ _

lemma scalarHeatDifference_randomComplex {I:Type*}[Fintype I](j:ℤ)(f:I → ℝ → ℂ)(hf:∀i,Measurable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M)(z:I → ℝ)(x:ℝ):
    scalarHeatDifference j (fun y=> randomComplex (fun i=> f i y) z) x=
      randomComplex (fun i=> scalarHeatDifference j (f i) x) z:=by
  unfold scalarHeatDifference
  rw [scalarHeat_randomComplex _ f hf hB,scalarHeat_randomComplex _ f hf hB]
  unfold randomComplex
  simp_rw [mul_sub,Finset.sum_sub_distrib]

def scalarHeatSqC (p:ℝ):ℝ≥0∞:=2*2^(p/2)*heatAdaptiveLpC p
def scalarHeatVectorC (p:ℝ):ℝ≥0∞:=(gaussianLower p)⁻¹*scalarHeatSqC p*gaussianUpper p
lemma scalarHeatSqC_finite {p:ℝ}(hp:1 < p):scalarHeatSqC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) (heatAdaptiveLpC_ne_top _)
lemma scalarHeatVectorC_finite {p:ℝ}(hp:1 < p):scalarHeatVectorC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (gaussianLower_pos (by linarith:0 < p)).ne')
    (scalarHeatSqC_finite hp)) (gaussianUpper_finite (by linarith))

/-- Actual all-p heat difference estimate with an arbitrary independent
finite Hilbert-valued input family, via the verified Gaussian vectorizer. -/
theorem scalar_heatDifference_vector_Lp {I:Type*}[Fintype I](S:Finset ℤ)(f:I → ℝ → ℂ)
    (hf:∀i,Measurable (f i))(hi:∀i,Integrable (f i))
    (hB:∀i,∃M:ℝ,∀x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑j∈S,∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2))^(p/2)) ≤ 
      scalarHeatVectorC p*(∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let g:I → S → ℝ → ℂ:=fun i j=> scalarHeatDifference j.val (f i)
  have hg:∀i j,Measurable (g i j):=fun i j=> scalarHeatDifference_measurable j.val (hf i)
  have h:=actual_gaussian_vectorize (J:=S) volume volume hp (scalarHeatSqC p) f g hf hg (fun z=> ?_ )
  · have he:∀x,(∑j:S,∑i,ENNReal.ofReal (‖g i j x‖^2))=∑j∈S,∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2):=
      fun x=>by
        unfold g
        exact Finset.sum_attach S (fun j:ℤ=>∑i,ENNReal.ofReal (‖scalarHeatDifference j (f i) x‖^2))
    simp_rw [he] at h
    exact h
  · let F:=fun x:ℝ=> randomComplex (fun i=> f i x) z
    have hmF:Measurable F:=Finset.univ.measurable_sum (fun i _=> measurable_const.mul (hf i))
    have hiF:Integrable F:=integrable_finsetSum _ (fun i _=> (hi i).const_mul _)
    let M:I → ℝ:=fun i=> Classical.choose (hB i)
    have hM:∀i x,‖f i x‖ ≤ M i:=fun i=> Classical.choose_spec (hB i)
    have hMF:∀x,‖F x‖ ≤ ∑i,‖(z i:ℂ)‖*M i:=by
      intro x
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=> by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM i x) (norm_nonneg _)))
    have h:=scalar_heatDifference_square_Lp S hmF hiF hMF hp
    have he:∀x,squareMoment (fun j:S=> randomComplex (fun i=> g i j x) z) p=
        (∑j∈S,ENNReal.ofReal (‖scalarHeatDifference j F x‖^2))^(p/2):=by
      intro x
      unfold squareMoment
      have hEq:∀j:S,randomComplex (fun i=> g i j x) z=scalarHeatDifference j.val F x:=
        fun j=> (scalarHeatDifference_randomComplex j.val f hf hB z x).symm
      simp_rw [hEq]
      congr 1
      exact Finset.sum_attach S (fun j:ℤ=>ENNReal.ofReal (‖scalarHeatDifference j F x‖^2))
    simp_rw [he]
    exact h

end
end Directional

end
