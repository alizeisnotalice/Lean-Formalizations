module

public import R136.BVFiniteApproxReconstruct
public import R136.ActualDifferentiation
public import R136.BVPolarLimit
public import R136.BVDensityPolar
public import R136.BVStrongApproximation
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! ## R136.ActualDetachmentAE -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma measurable_ball_mass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (s:ℝ):
    Measurable (fun x:BVSpace d=>μ (ball x s)):=by
  have H:Measurable (fun z:BVSpace d×BVSpace d=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) z):=
    measurable_const.indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have HH:=H.lintegral_prod_right' (ν:=μ)
  convert HH using 1
  funext x
  change μ (ball x s)=∫⁻ y,({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y) ∂μ
  have HI:(fun y=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y))=(ball x s).indicator (fun _=>1):=by
    funext y
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
  rw [HI,lintegral_indicator measurableSet_ball]
  simp

lemma ae_all_ball_mass_pos {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∀ s:ℝ,0< s→0<μ (ball x s):=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  intro s hs
  obtain ⟨C,hC,hRatio⟩:=hx
  obtain ⟨n,hn,hsn⟩:=(hRatio.and (fourRadius_tends.eventually (Iio_mem_nhds hs))).exists
  have H:0<μ (closedBall x (fourRadius n)):=by
    by_contra! h
    rw [le_antisymm h (zero_le),mul_zero] at hn
    exact not_le_of_gt (measure_closedBall_pos volume x (fourRadius_pos n)) hn
  exact H.trans_le (measure_mono (closedBall_subset_ball hsn))

/-- For every fixed d and aperture, the actual normalized improvement is
positive at almost every strong approximate continuity point in any
measurable set with its measurable exact approximate value. -/
theorem strongApprox_detachment_frequently {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,∃ᶠ k:ℕ in atTop,
        L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal < apertureAvg α u (dyadicRadius k) x :=by
  obtain ⟨η,hη,hNo⟩:=actual_uniform_strongApprox_detachment (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let P:=fun k (x:BVSpace d)=>apertureAvg α u (dyadicRadius k) x  ≤  L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal
  have hP(k:ℕ):MeasurableSet {x|P k x}:=by
    exact measurableSet_le (apertureAvg_continuous hu α (dyadicRadius_pos k)).measurable
      (hL.add (measurable_const.mul (measurable_ball_mass G.mass (4*dyadicRadius k)).ennreal_toReal))
  let E:=fun m:ℕ=>S∩⋂ k∈Ici m,{x|P k x}
  have hE(m:ℕ):MeasurableSet (E m):=hS.inter (MeasurableSet.biInter (to_countable (Ici m)) fun k _=>hP k)
  have hNull(m:ℕ):G.mass (E m)=0:=by
    by_contra! h
    let C:BadCarrier d α η:=
      {u:=u
       localIntegrable:=hu.locallyIntegrable
       gradient:=G
       E:=E m
       Emeas:=hE m
       Emass:=zero_lt_iff.mpr h
       L:=L
       approx:=fun x hx=>hApprox x hx.1
       k₀:=m
       failure:=by
         intro y hy k hk z hz
         have H:=mem_iInter₂.mp hy.2 k hk
         exact (ballAvg_le_apertureAvg hu α (dyadicRadius_pos k) y z hz).trans H }
    exact hNo.false C
  have hAE(m:ℕ):∀ᵐ x ∂G.mass,x∉E m:=by rw [ae_iff];simpa using hNull m
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hAE),ae_restrict_mem (μ:=G.mass) hS] with x hx hxS
  by_contra h
  have H:∀ᶠ k:ℕ in atTop,P k x:=by
    exact (not_frequently.mp h).mono fun k h=>le_of_not_gt h
  obtain ⟨m,hm⟩:=eventually_atTop.mp H
  apply hx m
  refine ⟨hxS,mem_iInter₂.mpr fun k hk=>hm k hk⟩

/-- Correct EReal limsup, allowing an infinite positive normalized excess. -/
theorem strongApprox_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,(η:EReal) ≤ limsup (fun k:ℕ=>
        (((apertureAvg α u (dyadicRadius k) x-L x)/((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  filter_upwards [H u hu G S hS L hL hApprox,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hPos
  apply le_limsup_of_frequently_le'
  apply hx.mono
  intro k hk
  have hM:0<(G.mass (ball x (4*dyadicRadius k))).toReal:=ENNReal.toReal_pos (hPos _ (mul_pos (by norm_num:0<(4:ℝ)) (dyadicRadius_pos k))).ne' (measure_ne_top _ _)
  have hD:0<(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal:=mul_pos (div_pos (dyadicRadius_pos _) (pow_pos (dyadicRadius_pos _) _)) hM
  exact_mod_cast (le_div_iff₀ hD).mpr (by linarith)

end
end R136

end

/-! ## R136.StrongApproxRepresentative -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

def actualPreciseRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop).toReal

lemma actualPreciseRep_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    Measurable (actualPreciseRep u):=by
  unfold actualPreciseRep
  exact measurable_ereal_toReal.comp (Measurable.limsup fun k=>continuous_coe_real_ereal.measurable.comp
    (ballAvg_continuous hu (dyadicRadius_pos k)).measurable)

lemma strongApprox_ballAvg_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (L:ℝ) {r:ℝ} (hr:0< r):ENNReal.ofReal |ballAvg u x r-L|   ≤  
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
  have H:=ballAvg_sub_abs_le (localIntegrable_ball hu x r) (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp)) (g₂:=fun _=>L)
  rw [ballAvg_const L x hr] at H
  have hI:Integrable (fun y=>|u y-L|) (volume.restrict (ball x r)):=
    ((localIntegrable_ball hu x r).sub (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp))).norm
  have hV:0<(volume (ball x r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
  rfl

lemma dyadicRadius_tends_pos:Tendsto dyadicRadius atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨dyadicRadius_tends,Eventually.of_forall dyadicRadius_pos⟩

lemma strongApproxValue_eq_preciseRep {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (x:BVSpace d) {L:ℝ} (hL:strongApproxValue u x L):actualPreciseRep u x=L:=by
  have H: Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x L (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HL:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 L):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using H'
  unfold actualPreciseRep
  have Hlim:limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop=(L:EReal):=(continuous_coe_real_ereal.continuousAt.tendsto.comp HL).limsup_eq
  rw [Hlim,EReal.toReal_coe]

lemma dyadicRadius_succ (n:ℕ):dyadicRadius (n+1)=dyadicRadius n/2:=by unfold dyadicRadius;rw [pow_succ,div_eq_mul_inv]
lemma dyadicRadius_antitone:Antitone dyadicRadius:=fun n m h=>pow_right_anti₀ (by norm_num:0 ≤ (2:ℝ)⁻¹) (by norm_num:(2:ℝ)⁻¹ ≤ 1) h

lemma exists_dyadic_majorant {r:ℝ} (hr:0< r) {N:ℕ} (hN:r< dyadicRadius N):
    ∃ k≥ N,r  ≤  dyadicRadius k ∧ dyadicRadius k  ≤  2*r:=by
  have H:∃ n:ℕ,dyadicRadius n< r:=(dyadicRadius_tends.eventually (Iio_mem_nhds hr)).exists
  let n:=Nat.find H
  have hn:dyadicRadius n< r:=Nat.find_spec H
  have hNn:N< n:=by
    by_contra! h
    exact not_le_of_gt (hn.trans hN) (dyadicRadius_antitone h)
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  have hkN:N  ≤  k:=by omega
  have hk':r  ≤  dyadicRadius k:=le_of_not_gt (Nat.find_min H (by omega:k< n))
  refine ⟨k,hkN,hk',?_⟩
  rw [hk,dyadicRadius_succ] at hn
  linarith

lemma posBallAvg_compare_factor {d:ℕ} [Nonempty (Fin d)] (f:BVSpace d→ℝ≥0∞) (x:BVSpace d)
    {r s:ℝ} (hr:0< r) (hrs:r  ≤  s) (hs:s  ≤  2*r):
    posBallAvg f x r   ≤   (2:ℝ≥0∞)^d*posBallAvg f x s:=by
  have hs0:0< s:=hr.trans_le hrs
  let Vr:=volume (ball x r)
  let Vs:=volume (ball x s)
  have hVr0:Vr≠0:=(measure_ball_pos volume _ hr).ne'
  have hVrt:Vr≠⊤:=measure_ball_lt_top.ne
  have hvol:Vs  ≤  (2:ℝ≥0∞)^d*Vr:=by
    unfold Vs Vr
    rw [volume_ball_scale x hs0,volume_ball_scale x hr]
    have H:ENNReal.ofReal (s^d)  ≤  (2:ℝ≥0∞)^d*ENNReal.ofReal (r^d):=by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_pow (by norm_num:0  ≤  (2:ℝ)),←ENNReal.ofReal_mul (by positivity:0  ≤  (2:ℝ)^d),←mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs0.le hs _)
    exact (mul_le_mul_left H _).trans_eq (by rw [mul_assoc])
  calc
    _ = (∫⁻ y in ball x r,f y)/Vr:=rfl
    _  ≤  (∫⁻ y in ball x s,f y)/Vr:=ENNReal.div_le_div_right (lintegral_mono' (Measure.restrict_mono (ball_subset_ball hrs) (le_refl _)) (le_refl _)) _
    _=posBallAvg f x s*Vs/Vr:=by rw [posAvg_mul_vol f x hs0]
    _  ≤  posBallAvg f x s*((2:ℝ≥0∞)^d*Vr)/Vr:=ENNReal.div_le_div_right (mul_le_mul_right hvol _) _
    _=_:=by
      rw [ENNReal.div_eq_inv_mul]
      calc
        _=(Vr⁻¹*Vr)*((2:ℝ≥0∞)^d*posBallAvg f x s):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hVr0 hVrt,one_mul]

lemma dyadicStrongApproxValue_iff {d:ℕ} [Nonempty (Fin d)] (u:BVSpace d→ℝ) (x:BVSpace d) (L:ℝ):
    strongApproxValue u x L ↔ Tendsto (fun k=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x (dyadicRadius k)) atTop (𝓝 0):=by
  constructor
  · intro H;exact H.comp dyadicRadius_tends_pos
  · intro H
    unfold strongApproxValue
    rw [tendsto_order]
    constructor
    · intro a ha;exact (not_lt_of_ge ((zero_le : 0≤ a)) ha).elim
    · intro a ha
      let f:=fun y=>ENNReal.ofReal |u y-L|
      have HT:Tendsto (fun k=>(2:ℝ≥0∞)^d*posBallAvg f x (dyadicRadius k)) atTop (𝓝 0):=by
        simpa only [mul_zero,Function.comp_def] using (ENNReal.continuous_const_mul (by simp:(2:ℝ≥0∞)^d≠⊤)).continuousAt.tendsto.comp H
      obtain ⟨N,hN⟩:=eventually_atTop.mp (HT.eventually (Iio_mem_nhds ha))
      filter_upwards [Ioo_mem_nhdsGT (dyadicRadius_pos N)] with r hr
      obtain ⟨k,hk,hrk,hkr⟩:=exists_dyadic_majorant hr.1 hr.2
      exact (posBallAvg_compare_factor f x hr.1 hrk hkr).trans_lt (hN k hk)

/-- Measurability of the full strong L¹ approximate continuity locus. -/
lemma measurableSet_strongApprox_locus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet {x:BVSpace d|strongApproxValue u x (actualPreciseRep u x)}:=by
  let L:=actualPreciseRep u
  have hL:Measurable L:=actualPreciseRep_measurable hu
  let g:=hu.aestronglyMeasurable.mk u
  have hg:Measurable g:=hu.aestronglyMeasurable.measurable_mk
  have hgeq:∀ᵐ x ∂volume,u x=g x:=hu.aestronglyMeasurable.ae_eq_mk
  let F:=fun k (x:BVSpace d)=>posBallAvg (fun y=>ENNReal.ofReal |g y-L x|) x (dyadicRadius k)
  have hF(k:ℕ):Measurable (F k):=by
    let s:=dyadicRadius k
    have hm:Measurable (fun z:BVSpace d×BVSpace d=>( {z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun z=>ENNReal.ofReal |g z.2-L z.1|) z):=
      (((hg.comp measurable_snd).sub (hL.comp measurable_fst)).abs.ennreal_ofReal).indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    have HI:Measurable (fun x:BVSpace d=>∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|):=by
      convert hm.lintegral_prod_right' (ν:=volume) using 1
      funext x
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball x s
      · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
      · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    change Measurable (fun x=> (∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|)/volume (ball x s))
    have Hvol:(fun x:BVSpace d=>volume (ball x s))=fun _=>volume (ball (0:BVSpace d) s):=by
      funext x;rw [volume_ball_scale x (dyadicRadius_pos k),volume_ball_scale (0:BVSpace d) (dyadicRadius_pos k)]
    exact HI.div (Hvol.symm ▸ measurable_const)
  have hEq(x:BVSpace d) (k:ℕ):posBallAvg (fun y=>ENNReal.ofReal |u y-L x|) x (dyadicRadius k)=F k x:=by
    unfold F posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hgeq] with y hy
    rw [hy]
  have heq:{x:BVSpace d|strongApproxValue u x (L x)}={x|limsup (fun k=>F k x) atTop=0}:=by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,dyadicStrongApproxValue_iff]
    simp_rw [hEq]
    constructor
    · exact fun H=>H.limsup_eq
    · intro H
      rw [tendsto_order]
      exact ⟨fun a ha=>False.elim (not_lt_of_ge ((zero_le : 0≤ a)) ha),fun b hb=>((limsup_le_iff (u:=fun k=>F k x) (f:=atTop) (x:=0)).mp H.le) b hb⟩
  change MeasurableSet {x:BVSpace d|strongApproxValue u x (L x)}
  rw [heq]
  have Hm:Measurable (fun x=>limsup (fun k=>F k x) atTop):=Measurable.limsup hF
  have HE:{x:BVSpace d|limsup (fun k=>F k x) atTop=0}={x|limsup (fun k=>F k x) atTop ≤ 0}:=by
    ext x;exact eq_bot_iff
  rw [HE]
  exact measurableSet_le Hm measurable_const

end
end R136

end

/-! ## R136.ActualStrongContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def strongContinuityLocus {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):={x|∃ L:ℝ,strongApproxValue u x L}

lemma strongContinuityLocus_canonical {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    strongContinuityLocus u={x|strongApproxValue u x (actualPreciseRep u x)}:=by
  ext x
  constructor
  · rintro ⟨L,hL⟩
    rw [mem_setOf_eq,strongApproxValue_eq_preciseRep hu x hL]
    exact hL
  · intro hx;exact ⟨_,hx⟩

lemma strongContinuityLocus_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet (strongContinuityLocus u):=by
  rw [strongContinuityLocus_canonical hu]
  exact measurableSet_strongApprox_locus hu

/-- Quantitative detachment on the complete actual strong approximate
continuity locus of any BV input. This theorem states actual continuum
aperture ball averages, genuine distributional variation, exact canonical
approximate representative, and all dyadic scales in an EReal limsup. -/
theorem actual_strongContinuity_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ G:PolarGradient univ u,
      ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
        ((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_limsup (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  apply H u hu G _ (strongContinuityLocus_measurable hu) (actualPreciseRep u) (actualPreciseRep_measurable hu)
  intro x hx
  rwa [strongContinuityLocus_canonical hu] at hx

lemma preciseRep_nonneg_on_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (hn:∀ x,0 ≤ u x) {x:BVSpace d} (hx:x∈strongContinuityLocus u):0 ≤ actualPreciseRep u x:=by
  have hL:strongApproxValue u x (actualPreciseRep u x):=by rwa [strongContinuityLocus_canonical hu] at hx
  have H:Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x _ (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HT:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 (actualPreciseRep u x)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact H'
  apply ge_of_tendsto' HT
  intro k
  exact div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg

/-- Strict detachment for the true all-positive-radius maximal operator on
actual strong approximate continuity points of nonnegative BV data. -/
theorem actual_strongContinuity_strict_contact {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α)
    {u:BVSpace d→ℝ} (hu:Integrable u volume) (hn:∀ x,0 ≤ u x) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal (actualPreciseRep u x)< posMax α (fun y=>ENNReal.ofReal (u y)) x:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hS:=strongContinuityLocus_measurable hu
  have hL(x:BVSpace d) (hx:x∈strongContinuityLocus u):strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hx
  filter_upwards [H u hu G _ hS _ (actualPreciseRep_measurable hu) hL,
      ae_restrict_mem (μ:=G.mass) hS,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hxS hPos
  obtain ⟨k,hk⟩:=hx.exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hB:0 ≤ actualPreciseRep u x:=preciseRep_nonneg_on_strongLocus hu hn hxS
  have hA:actualPreciseRep u x< apertureAvg α u s x:=by
    have H:0 ≤ η*(s/s^d)*(G.mass (ball x (4*s))).toReal:=by positivity
    linarith
  obtain ⟨v,hv,hval⟩:=(isCompact_closedBall (0:BVSpace d) (α*s)).exists_sSup_image_eq
    ⟨0,by simp [mem_closedBall,dist_zero_right,mul_nonneg hα.le hs.le]⟩
    (show ContinuousOn (fun v:BVSpace d=>ballAvg u (x+v) s) _ from ((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn)
  have hCenter:dist (x+v) x ≤ α*s:=by
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa [mem_closedBall,dist_zero_right] using hv
  have H:actualPreciseRep u x< ballAvg u (x+v) s:=by
    rw [apertureAvg_eq_offset_image,hval] at hA
    exact hA
  apply ((ENNReal.ofReal_lt_ofReal_iff (hB.trans_lt H)).mpr H).trans_le
  rw [←posBallAvg_real hu hn (x+v) hs]
  exact posAvg_le_max hs hCenter

end
end R136

end

/-! ## R136.BVGradientRepresentation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- A finite-reference-measure L² distribution bound in each coordinate
genuinely yields a finite polar gradient. All coordinates are recovered by
the Hilbert representation and no distribution assumption is introduced. -/
theorem actualGradient_of_L2_actions {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (hBound:∀ i:Fin d,∃ C:ℝ,0 ≤ C ∧ ∀ φ:BVTestSpace d,
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖ ≤ C*‖BVTestL2 μ φ‖):
    ∃ G:PolarGradient univ u,G.mass≪μ:=by
  have hr(i:Fin d):∃ F:Lp ℝ 2 μ,
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=∫ x,φ.1 x*F x ∂μ:=by
    obtain ⟨C,hC,hb⟩:=hBound i
    exact BVTestAction_representation μ u hu _ hC hb
  choose F hF using hr
  let f(i:Fin d):BVSpace d→ℝ:=(Lp.aestronglyMeasurable (F i)).mk (F i)
  have hfm(i:Fin d):Measurable (f i):=(Lp.aestronglyMeasurable (F i)).stronglyMeasurable_mk.measurable
  have hfe(i:Fin d):f i=ᵐ[μ]F i:=(Lp.aestronglyMeasurable (F i)).ae_eq_mk.symm
  have hfi(i:Fin d):Integrable (f i) μ:=((Lp.memLp (F i)).integrable (by norm_num)).congr (hfe i).symm
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V μ:=integrable_finsetSum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂μ:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂μ:=by
      have H:=hF i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=∫ x,φ x*F i x ∂μ at H
      rw [H]
      exact integral_congr_ae ((hfe i).symm.mono (fun x hx=>by change φ x*(F i) x=φ x*f i x;rw [hx]))
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) μ:=
      (hfi i).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB))
    calc
      _ = -(∫ x,∑ i:Fin d,v i*(u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        conv_lhs => rw [hv]
        simp only [_root_.map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i:Fin d,v i*(-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        rw [integral_finsetSum _ (fun i _=>(local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK (EuclideanSpace.single i 1)).const_mul _)]
        simp_rw [integral_const_mul,mul_neg,Finset.sum_neg_distrib]
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂μ) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂μ:=by
        rw [integral_finsetSum _ (fun i _=>(hT i).const_mul _)]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        unfold V
        simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,one_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  exact ⟨densityPolar μ V hVm hVi hDeriv,withDensity_absolutelyContinuous _ _⟩

end
end R136

end

/-! ## R136.BVWeightedTruncation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

def absTestKernel {d:ℕ} (φ:BVSpace d→ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma absTestKernel_bound {d:ℕ} (φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x|≤ B) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y≤ ENNReal.ofReal B:=by
  unfold absTestKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      lintegral_mono (fun x=>mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x)) _)
    _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma absTestKernel_eq_mollification {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y=ENNReal.ofReal (mollification (fun x=>|φ x|) n y):=by
  let b:=shrinkingBump d n
  let k:=b.normed volume
  have hK:HasCompactSupport k:=b.hasCompactSupport_normed (μ:=volume)
  have hk:Continuous k:=b.continuous_normed
  have hI:Integrable (fun x=>|φ x| *k (y-x)) volume:=
    hK.convolutionExists_right (lsmul ℝ ℝ) hφ.abs.locallyIntegrable hk y
  change (∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal (k (x-y)))=
    ENNReal.ofReal (∫ x,|φ x| *k (y-x))
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun x=>mul_nonneg (abs_nonneg _) (b.nonneg_normed _)))]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (abs_nonneg _),show k (x-y)=k (y-x) from by
    rw [show x-y= -(y-x) by abel];exact b.normed_neg _]

lemma absTestKernel_tends {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (y:BVSpace d):
    Tendsto (fun n=>absTestKernel φ n y) atTop (𝓝 (ENNReal.ofReal |φ y|)):=by
  simp_rw [absTestKernel_eq_mollification φ hφ]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  have H:=ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume) (φ:=shrinkingBump d)
    (shrinkingBump_radius_tends d) hφ.abs y
  convert H using 1
  funext n
  unfold mollification
  rw [←convolution_flip]
  congr 1
  ext a b
  simp [lsmul_apply,mul_comm]

lemma truncKernel_le_absTestKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):
    truncKernel u φ l δ n y ≤ absTestKernel φ n y:=by
  apply lintegral_mono
  intro x
  calc
    _ ≤ ENNReal.ofReal 1*ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) _) _
    _=_:=by simp

/-- The actual hard minimum has distribution bounded by integration of the
absolute test against input variation, rather than merely the sup norm. -/
theorem hardMin_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (l:ℝ)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,min (u x) l*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hB':∀ x,|φ x|≤ B:=fun x=>by simpa only [Real.norm_eq_abs] using hB x
  have hInt:Integrable (fun x=>|φ x|) G.mass:=
    (integrable_const B).mono' hφ.continuous.abs.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (abs_nonneg _)];exact hB' x)
  have Hker:Tendsto (fun n=>∫⁻ x,absTestKernel φ n x ∂G.mass) atTop (𝓝 (∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass)):=by
    apply tendsto_lintegral_of_dominated_convergence (fun _=>ENNReal.ofReal B)
    · intro n
      rw [show absTestKernel φ n=(fun x=>ENNReal.ofReal (mollification (fun x=>|φ x|) n x)) from funext (absTestKernel_eq_mollification φ hφ.continuous n)]
      exact (mollification_contDiff hφ.continuous.abs.locallyIntegrable n).continuous.measurable.ennreal_ofReal
    · intro n
      exact Eventually.of_forall (absTestKernel_bound φ hB' n)
    · rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    · exact Eventually.of_forall (absTestKernel_tends φ hφ.continuous)
  have hKmul:Tendsto (fun n=>ENNReal.ofReal ‖v‖*(∫⁻ x,absTestKernel φ n x ∂G.mass)) atTop (𝓝
      (ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass))):=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp Hker
  have hSoft(δ:ℝ):ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v|≤
      ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=by
    apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v).abs) hKmul
    intro n
    exact (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans
      (mul_le_mul_right (lintegral_mono (truncKernel_le_absTestKernel u φ l δ n)) _)
  have hHard:ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v|≤ ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=
    le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
      (fun n=>hSoft (1/((n:ℝ)+1)))
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>abs_nonneg _)),
    ←ENNReal.ofReal_mul (norm_nonneg _)] at hHard
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))).mp hHard

end
end R136

end

/-! ## R136.BVAbsoluteValue -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma BVTest_L1_le_L2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    (∫ x,|φ.1 x| ∂μ) ≤ (μ univ ^ (1/2:ℝ)).toReal*‖BVTestL2 μ φ‖:=by
  have hL:=BVTestSpace_memLp μ φ
  have hI:=hL.integrable (by norm_num)
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ) (p:=1) (q:=2) (by norm_num) hL.aestronglyMeasurable
  have H0:eLpNorm (φ:BVSpace d→ℝ) 1 μ=∫⁻ x,ENNReal.ofReal |φ.1 x| ∂μ:=by
    rw [eLpNorm_one_eq_lintegral_enorm hL.aestronglyMeasurable]
    simp only [←ofReal_norm,Real.norm_eq_abs]
  rw [H0,←ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)] at H
  have Htop:eLpNorm (φ:BVSpace d→ℝ) 2 μ * μ univ ^ (1/1 - 1/(2:ℝ)) < ⊤:=
    ENNReal.mul_lt_top hL.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top _ _).ne)
  norm_num at H
  have H':=ENNReal.toReal_mono
    (ENNReal.mul_lt_top hL.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num:0≤(1/2:ℝ)) (measure_lt_top μ univ).ne)).ne H
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _),ENNReal.toReal_mul,mul_comm] at H'
  rw [BVTestL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
  exact H'

lemma abs_hardMin_identity (x:ℝ):|x|= -(min x 0 + min (-x) 0):=by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left h,min_eq_right (by linarith:0 ≤ -x)];ring
  · rw [abs_of_nonneg h,min_eq_right h,min_eq_left (by linarith: -x≤0)];ring

lemma absolute_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,|u x| *fderiv ℝ φ x v| ≤ 2*‖v‖*(∫ x,|φ x| ∂G.mass):=by
  have H1:=hardMin_weighted_action hu G 0 φ hφ hK v
  have H2:=hardMin_weighted_action hu.neg (negativePolar G) 0 φ hφ hK v
  change |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass) at H2
  have h1:=local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have h2:=local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have he:(∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min (-u x) 0*fderiv ℝ φ x v)):=by
    change (∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min ((-u) x) 0*fderiv ℝ φ x v))
    rw [←integral_add h1 h2,←integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |u x| *fderiv ℝ φ x v= -(min (u x) 0*fderiv ℝ φ x v+min (-u x) 0*fderiv ℝ φ x v)
    rw [abs_hardMin_identity (u x)]
    ring
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [H1,H2]

/-- Absolute value of a genuine BV function has an actual finite derivative
absolutely continuous with respect to its original variation. -/
theorem actualBV_absolute_polar {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ H:PolarGradient univ (fun x=>|u x|),H.mass≪G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hAbs:LocallyIntegrable (fun x=>|u x|) volume:=by simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  apply actualGradient_of_L2_actions G.mass (fun x=>|u x|) hAbs
  intro i
  let C:ℝ:=2*(G.mass univ ^ (1/2:ℝ)).toReal
  refine ⟨C,by positivity,?_⟩
  intro φ
  let v:=EuclideanSpace.single i (1:ℝ)
  change ‖-(∫ x,|u x| *fderiv ℝ φ.1 x v)‖ ≤ C*‖BVTestL2 G.mass φ‖
  rw [norm_neg,Real.norm_eq_abs]
  have H:=absolute_weighted_action hu G φ.1 φ.2.1 φ.2.2 v
  have hv:‖v‖=1:=by simp [v]
  rw [hv,mul_one] at H
  exact H.trans (by unfold C;nlinarith [BVTest_L1_le_L2 G.mass φ])

end
end R136

end

/-! ## R136.BVDifferencePolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma pullPolar_measurable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)):Measurable (pullPolar G μ):=
  (Measure.measurable_rnDeriv G.mass μ).ennreal_toReal.smul G.polar_measurable

lemma pullPolar_inner_test {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x) v ∂μ)=
      ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have H:=integral_rnDeriv_smul ha (f:=fun x=>φ x*@inner ℝ _ _ (G.polar x) v)
  change (∫ x,(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v) ∂μ)=_ at H
  rw [←H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change φ x*@inner ℝ _ _ (pullPolar G μ x) v=(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v)
  rw [pullPolar,real_inner_smul_left,smul_eq_mul,mul_left_comm]

lemma pullPolar_inner_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (pullPolar G μ x) v) μ:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ
  apply ((pullPolar_integrable G μ ha).norm.const_mul (C*‖v‖)).mono'
    (hφ.aestronglyMeasurable.mul ((pullPolar_measurable G μ).aestronglyMeasurable.inner aestronglyMeasurable_const))
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (pullPolar G μ x) v‖ ≤ C*‖v‖*‖pullPolar G μ x‖
  rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs]
  calc
    _ ≤ C*|@inner ℝ _ _ (pullPolar G μ x) v|:=mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
    _ ≤ C*(‖pullPolar G μ x‖*‖v‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (le_trans (norm_nonneg _) (hC x))
    _ = C*‖v‖*‖pullPolar G μ x‖:=by ring

def differenceDensity {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u) (H:PolarGradient univ w)
    (x:BVSpace d):BVSpace d:=pullPolar G (G.mass+H.mass) x-pullPolar H (G.mass+H.mass) x

def differencePolar {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w):PolarGradient univ (fun x=>u x-w x):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  refine densityPolar μ (differenceDensity G H)
    ((pullPolar_measurable G μ).sub (pullPolar_measurable H μ))
    ((pullPolar_integrable G μ hG).sub (pullPolar_integrable H μ hH)) ?_
  intro φ hφ hK v
  change -(∫ x,(u x-w x)*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x-pullPolar H μ x) v ∂μ
  simp_rw [sub_mul,inner_sub_left,mul_sub]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable hw φ (hφ.of_le (by norm_num)) hK v),
    integral_sub (pullPolar_inner_test_integrable G μ hG φ hφ.continuous hK v)
      (pullPolar_inner_test_integrable H μ hH φ hφ.continuous hK v),
    pullPolar_inner_test G μ hG φ v,pullPolar_inner_test H μ hH φ v,
    ←G.ibp φ hφ hK (subset_univ _) v,←H.ibp φ hφ hK (subset_univ _) v]
  ring

end
end R136

end

/-! ## R136.BVFullLocality -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_sub {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    {x:BVSpace d} {L M:ℝ} (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    strongApproxValue (fun z=>u z-w z) x (L-M):=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r=>posBallAvg (fun z=>ENNReal.ofReal |u z-L|) x r+
      posBallAvg (fun z=>ENNReal.ofReal |w z-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0) from by
      simpa only [add_zero] using hL.add hM) (Eventually.of_forall (fun _=>zero_le))
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  calc
    _ ≤ (∫⁻ z in ball x r,ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|)/volume (ball x r):=by
      apply mul_le_mul_left
      apply lintegral_mono
      intro z
      change ENNReal.ofReal |u z-w z-(L-M)| ≤ ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|
      rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),show u z-w z-(L-M)=u z-L-(w z-M) by ring]
      apply ENNReal.ofReal_le_ofReal
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (u z-L) (-(w z-M))
    _=_:=by
      have hm : AEMeasurable (fun z => ENNReal.ofReal |u z-L|) volume := by
        have H : AEMeasurable (fun z => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) z|) volume :=
          (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
        exact H.congr (Eventually.of_forall (fun z => by simp only [Pi.sub_apply]))
      rw [lintegral_add_left' hm.restrict]
      exact ENNReal.add_div

/-- Locality of the genuine vector derivative of two BV functions on any
measurable set where their finite strong approximate values agree. -/
theorem actualBV_vectorDensity_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    pullPolar G (G.mass+H.mass)=ᵐ[(G.mass+H.mass).restrict A] pullPolar H (G.mass+H.mass):=by
  have hzero:=actualBV_mass_zero_strongLevel (hu.sub hw) (differencePolar hu hw G H) hA
    (fun x hx=>by
      obtain ⟨L,hL,hM⟩:=hcontact x hx
      have he : u-w = (fun z => u z-w z) := by funext z; rw [Pi.sub_apply]
      rw [he]
      simpa only [_root_.sub_self] using strongApproxValue_sub hu hw hL hM)
  change vectorDensity (G.mass+H.mass) (differenceDensity G H) A=0 at hzero
  have hF:Measurable (differenceDensity G H):=
    (pullPolar_measurable G _).sub (pullPolar_measurable H _)
  filter_upwards [vectorDensity_zero_ae hF hA hzero] with x hx
  exact sub_eq_zero.mp hx

theorem actualBV_mass_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    G.mass.restrict A=H.mass.restrict A:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hv:=actualBV_vectorDensity_eq_on_strongContact hu hw G H hA hcontact
  have hrn:G.mass.rnDeriv μ=ᵐ[μ.restrict A]H.mass.rnDeriv μ:=by
    filter_upwards [hv,ae_restrict_of_ae (pullPolar_norm G μ hG),ae_restrict_of_ae (pullPolar_norm H μ hH),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.mass μ),ae_restrict_of_ae (Measure.rnDeriv_lt_top H.mass μ)] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  letI : H.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [←Measure.withDensity_rnDeriv_eq G.mass μ hG,←Measure.withDensity_rnDeriv_eq H.mass μ hH,
    restrict_withDensity hA,restrict_withDensity hA,withDensity_congr_ae hrn]

end
end R136

end
/-! ## R136.ActualAbsoluteContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_abs {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun y=>|u y|) x |L|:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_left
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)

lemma strongAbs_locus_subset {d:ℕ} (u:BVSpace d→ℝ):
    strongContinuityLocus u⊆strongContinuityLocus (fun x=>|u x|):=by
  rintro x ⟨L,hL⟩
  exact ⟨_,strongApproxValue_abs hL⟩

/-- The true variation of |u| agrees with that of u on the entire canonical
strong approximate continuity locus, without invoking a BV chain rule. -/
theorem absolute_mass_eq_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u) (H:PolarGradient univ (fun x=>|u x|)):
    G.mass.restrict (strongContinuityLocus u)=H.mass.restrict (strongContinuityLocus u):=by
  let S:=strongContinuityLocus u
  let L:=actualPreciseRep u
  let A:=S∩{x|0 ≤ L x}
  let B:=S∩{x|L x<0}
  have hS:MeasurableSet S:=strongContinuityLocus_measurable hu
  have hL:Measurable L:=actualPreciseRep_measurable hu
  have hA:MeasurableSet A:=hS.inter (measurableSet_le measurable_const hL)
  have hB:MeasurableSet B:=hS.inter (measurableSet_lt hL measurable_const)
  have hAB:Disjoint A B:=by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (show 0≤ L x from hx.2)) (show L x<0 from hy.2)
  have hCover:S=A∪B:=by
    ext x
    change x∈S↔(x∈S ∧ 0 ≤ L x) ∨ (x∈S ∧ L x<0)
    rw [←and_or_left]
    exact ⟨fun h=>⟨h,le_or_gt 0 (L x)⟩,And.left⟩
  have hP(x:BVSpace d) (hx:x∈S):strongApproxValue u x (L x):=by
    change x∈strongContinuityLocus u at hx
    rwa [strongContinuityLocus_canonical hu] at hx
  have heA:G.mass.restrict A=H.mass.restrict A:=by
    apply actualBV_mass_eq_on_strongContact hu.locallyIntegrable hu.abs.locallyIntegrable G H hA
    intro x hx
    refine ⟨L x,hP x hx.1,?_⟩
    simpa only [abs_of_nonneg (show 0≤ L x from hx.2)] using strongApproxValue_abs (hP x hx.1)
  have heB:G.mass.restrict B=H.mass.restrict B:=by
    change (negativePolar G).mass.restrict B=_
    apply actualBV_mass_eq_on_strongContact hu.neg.locallyIntegrable hu.abs.locallyIntegrable (negativePolar G) H hB
    intro x hx
    refine ⟨-L x,strongApproxValue_neg (hP x hx.1),?_⟩
    simpa only [abs_of_neg (show L x<0 from hx.2)] using strongApproxValue_abs (hP x hx.1)
  change G.mass.restrict S=H.mass.restrict S
  rw [hCover,Measure.restrict_union hAB hB,Measure.restrict_union hAB hB,heA,heB]

/-- Strict noncentred maximal detachment holds for |u| at |Du|-almost every
genuine strong approximate continuity point of any integrable real BV input. -/
theorem absolute_strongLocus_strict_contact {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α) {u:BVSpace d→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal |actualPreciseRep u x|< posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  obtain ⟨H,hH⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  rw [absolute_mass_eq_strongLocus hu G H]
  have Hc:=actual_strongContinuity_strict_contact α hα hu.abs (fun _=>abs_nonneg _) H
  have hc:=ae_mono (Measure.restrict_mono (strongAbs_locus_subset u) (le_refl _)) Hc
  filter_upwards [hc,ae_restrict_mem (μ:=H.mass) (strongContinuityLocus_measurable hu)] with x hx hxS
  have hL:strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hxS
  rw [←strongApproxValue_eq_preciseRep hu.abs x (strongApproxValue_abs hL)]
  exact hx

end
end R136

end

/-! ## R136.BVActualDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Every measure annihilating finite codimension-one Hausdorff measure sets
sees genuine strong approximate continuity of an integrable BV input almost
everywhere. This proves the diffuse concentration bridge by actual
finite-perimeter layers, Vitali covers, vanishing high-level budgets and
mean-oscillation estimates, without postulating the BV structure theorem. -/
theorem actualBV_diffuse_strongApprox_measurable_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  obtain ⟨t,hDense,hLevel⟩:=actualBV_dense_good_levels_ae hm hu.locallyIntegrable G ν hν
  have hOsc:=actualBV_mean_oscillation_diffuse_ae hu.locallyIntegrable G ν hν
  have hp:ν (approxPlusInfinity u)=0:=hν _ ((actualBV_plusInfinity_hausdorff_null hm hu G).trans_lt (by simp))
  have hn:ν (approxPlusInfinity (fun y=> -u y))=0:=hν _
    ((actualBV_plusInfinity_hausdorff_null hm.neg hu.neg (negativePolar G)).trans_lt (by simp))
  have hpAE:∀ᵐ x ∂ν,x∉approxPlusInfinity u:=by rw [ae_iff];simpa using hp
  have hnAE:∀ᵐ x ∂ν,x∉approxPlusInfinity (fun y=> -u y):=by rw [ae_iff];simpa using hn
  filter_upwards [hLevel,hOsc,hpAE,hnAE] with x hx hox hpx hnx
  exact strong_approx_of_dense_finite_levels hu.locallyIntegrable x hpx hnx hox t hDense hx

def polarGradient_ae_congr {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u)
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):PolarGradient univ w where
  mass:=G.mass
  finite:=G.finite
  supported:=G.supported
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=G.polar_unit
  ibp:=by
    intro φ hφ hK hD v
    rw [←G.ibp φ hφ hK hD v]
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with x hx
    change w x*fderiv ℝ φ x v=u x*fderiv ℝ φ x v
    rw [hx]

lemma strongApproxValue_ae_congr {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w) {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  unfold strongApproxValue at *
  convert hL using 1
  funext r
  unfold posBallAvg
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  change ENNReal.ofReal |w y-L|=ENNReal.ofReal |u y-L|
  rw [hy]

theorem actualBV_diffuse_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  let U:=hu.1.mk u
  have hU:Measurable U:=hu.1.stronglyMeasurable_mk.measurable
  have he:u=ᵐ[(volume:Measure (BVSpace (n+1)))]U:=hu.1.ae_eq_mk
  have hUi:Integrable U volume:=hu.congr he
  have H:=actualBV_diffuse_strongApprox_measurable_ae hU hUi (polarGradient_ae_congr G he) ν hν
  filter_upwards [H] with x hx
  obtain ⟨L,hL⟩:=hx
  exact ⟨L,strongApproxValue_ae_congr he.symm hL⟩

/-- True strong approximate continuity also holds for every Lebesgue-a.e.
locally integrable function, from Mathlib's actual Vitali differentiation. -/
theorem actualStrongApprox_lebesgue_ae {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume):∀ᵐ x ∂volume,strongApproxValue u x (u x):=by
  have H:=(Besicovitch.vitaliFamily (volume:Measure (BVSpace d))).ae_tendsto_lintegral_enorm_sub_div hu
  filter_upwards [H] with x hx
  have ht:=hx.comp (Besicovitch.tendsto_filterAt volume x)
  unfold strongApproxValue
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (BVSpace d))] ball x r:=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (BVSpace d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  change (∫⁻ y in closedBall x r,‖u y-u x‖ₑ)/volume (closedBall x r)=posBallAvg (fun y=>ENNReal.ofReal |u y-u x|) x r
  rw [Measure.restrict_congr_set he,Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [posBallAvg,←ofReal_norm,Real.norm_eq_abs]

end
end R136

end

/-! ## R136.CanonicalHausdorffDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- For any finite actual Borel measure, there is a measurable countable
finite-Hausdorff-measure core that captures all mass on such sets. -/
theorem finiteMeasure_Hcore_exists {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    ∃ A:ℕ→Set (BVSpace d), (∀ k,MeasurableSet (A k) ∧ μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,A k)=0:=by
  let Z:Set ℝ:={z|∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ z=(μ A).toReal}
  have hZne:Z.Nonempty:=⟨0,∅,MeasurableSet.empty,by simp,by simp⟩
  have hZbd:BddAbove Z:=by
    refine ⟨(μ univ).toReal,?_⟩
    rintro z ⟨A,hAm,hAH,hz⟩
    rw [hz]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
  let L:=sSup Z
  have H(k:ℕ):∃ A:Set (BVSpace d),MeasurableSet A ∧ μH[(n:ℝ)] A<⊤ ∧ L-1/((k:ℝ)+1)<(μ A).toReal:=by
    obtain ⟨z,hz,hL⟩:=exists_lt_of_lt_csSup hZne (sub_lt_self L (by positivity:0<1/((k:ℝ)+1)))
    obtain ⟨A,hAm,hAH,he⟩:=hz
    exact ⟨A,hAm,hAH,he ▸ hL⟩
  choose A hAm hAH hAμ using H
  let B:=⋃k,A k
  have hBm:MeasurableSet B:=MeasurableSet.iUnion hAm
  have hNull(S:Set (BVSpace d)) (hSm:MeasurableSet S) (hSH:μH[(n:ℝ)] S<⊤):μ (S\B)=0:=by
    have Hk(k:ℕ):(μ (S\B)).toReal≤1/((k:ℝ)+1):=by
      have hU:MeasurableSet (A k∪S):=(hAm k).union hSm
      have hUH:μH[(n:ℝ)] (A k∪S)<⊤:=(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hAH k,hSH⟩)
      have hL:(μ (A k∪S)).toReal≤ L:=le_csSup hZbd ⟨_,hU,hUH,rfl⟩
      have hDisj:Disjoint (A k) (S\B):=by
        rw [Set.disjoint_left]
        intro x hx hy
        exact hy.2 (mem_iUnion.mpr ⟨k,hx⟩)
      have H:μ (A k)+μ (S\B)≤μ (A k∪S):=by
        rw [←measure_union hDisj (hSm.diff hBm)]
        exact measure_mono (union_subset_union le_rfl (diff_subset))
      have H':=(ENNReal.toReal_mono (measure_ne_top μ _) H)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at H'
      linarith [hAμ k]
    have h0:(μ (S\B)).toReal≤0:=ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat Hk
    by_contra h
    exact (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top μ _⟩) (le_antisymm h0 ENNReal.toReal_nonneg)
  refine ⟨A,fun k=>⟨hAm k,hAH k⟩,?_⟩
  intro S hS
  let T:=toMeasurable (μH[(n:ℝ)]) S
  have hTm:MeasurableSet T:=measurableSet_toMeasurable _ _
  have hTH:μH[(n:ℝ)] T<⊤:=by simpa [T,measure_toMeasurable] using hS
  exact measure_mono_null (Set.diff_subset_diff_left (subset_toMeasurable _ _)) (hNull T hTm hTH)

def HcorePieces {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):ℕ→Set (BVSpace d):=
  Classical.choose (finiteMeasure_Hcore_exists μ n)
lemma HcorePieces_spec {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    (∀ k,MeasurableSet (HcorePieces μ n k) ∧ μH[(n:ℝ)] (HcorePieces μ n k)<⊤) ∧
      ∀ S:Set (BVSpace d),μH[(n:ℝ)] S<⊤→μ (S\⋃k,HcorePieces μ n k)=0:=
  Classical.choose_spec (finiteMeasure_Hcore_exists μ n)

def Hcore {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Set (BVSpace d):=
  ⋃ k,HcorePieces μ n k
lemma Hcore_measurable {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):MeasurableSet (Hcore μ n):=
  MeasurableSet.iUnion (fun k=>(HcorePieces_spec μ n).1 k |>.1)

def HdiffusePart {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  μ.restrict (Hcore μ n)ᶜ
lemma HdiffusePart_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):HdiffusePart μ n≤μ:=
  Measure.restrict_le_self
lemma HdiffusePart_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):HdiffusePart μ n S=0:=by
  rw [HdiffusePart,Measure.restrict_apply' (Hcore_measurable μ n).compl]
  exact (HcorePieces_spec μ n).2 S hS
lemma HdiffusePart_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):
    ν≤ HdiffusePart μ n:=by
  have hB:ν (Hcore μ n)=0:=measure_iUnion_null (fun k=>hH _ ((HcorePieces_spec μ n).1 k).2)
  have hEq:ν.restrict (Hcore μ n)ᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hB)
  rw [←hEq]
  exact Measure.restrict_mono (le_refl _) hν

end
end R136

end

/-! ## R136.ActualDiffuseDetachment -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual uniform dyadic detachment on every diffuse measure dominated by
the input variation (sum of a Lebesgue-a.c. and a codimension-one diffuse
measure). Nothing about the strong representative is an extra hypothesis:
it follows from the actual BV layer and Hausdorff arguments. -/
theorem actual_diffuse_detachment_limsup {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u) (μa μc:Measure (BVSpace (n+1))),
        μa≤ G.mass→μc≤ G.mass→μa≪volume→
        (∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→μc A=0)→
        ∀ᵐ x ∂(μa+μc),(η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=actual_strongContinuity_detachment_limsup (d:=n+1) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G μa μc ha hc hAa hCc
  have hS:=strongContinuityLocus_measurable hu
  have HH:=H u hu G
  rw [ae_restrict_iff' hS] at HH
  have hA:∀ᵐ x ∂μa,x∈strongContinuityLocus u:=by
    filter_upwards [hAa.ae_le (actualStrongApprox_lebesgue_ae hu.locallyIntegrable)] with x hx
    exact ⟨u x,hx⟩
  have hC:∀ᵐ x ∂μc,x∈strongContinuityLocus u:=actualBV_diffuse_strongApprox_ae hu G μc hCc
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [ae_mono ha HH,hA] with x hx hs
    exact hx hs
  · filter_upwards [ae_mono hc HH,hC] with x hx hs
    exact hx hs

/-- Real signed BV strict detachment on every codimension-one diffuse
measure dominated by the actual variation. The absolute-value variation
transfer is proved, not assumed. -/
theorem actual_diffuse_absolute_strict_contact {n:ℕ} (α:ℝ) (hα:0<α)
    {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:ν≤ G.mass)
    (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,ENNReal.ofReal |actualPreciseRep u x|< posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  have HH:=absolute_strongLocus_strict_contact α hα hu G
  rw [ae_restrict_iff' (strongContinuityLocus_measurable hu)] at HH
  filter_upwards [ae_mono hν HH,actualBV_diffuse_strongApprox_ae hu G ν hH] with x hx hs
  exact hx hs

end
end R136

end

/-! ## R136.ActualCantorMass -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual Lebesgue absolutely continuous variation (Radon-Nikodym part). -/
def actualACMass {d:ℕ} (μ:Measure (BVSpace d)):Measure (BVSpace d):=
  volume.withDensity (μ.rnDeriv volume)

/-- Canonical diffuse singular variation: the largest singular submeasure
annihilating every finite codimension-one Hausdorff-measure set. Equivalently
this is the usual BV Cantor variation after identification of the jump part. -/
def actualCantorMass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  HdiffusePart (μ.singularPart volume) n

lemma actualACMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:actualACMass μ≤μ:=
  Measure.withDensity_rnDeriv_le μ volume

lemma actualCantorMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):actualCantorMass μ n≤μ:=
  (HdiffusePart_le _ _).trans (μ.singularPart_le volume)

lemma actualACMass_ac {d:ℕ} (μ:Measure (BVSpace d)):actualACMass μ≪volume:=
  withDensity_absolutelyContinuous _ _

lemma actualCantorMass_singular {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    actualCantorMass μ n⟂ₘ volume:=
  (μ.mutuallySingular_singularPart volume).mono_ac (Measure.absolutelyContinuous_of_le (HdiffusePart_le _ n)) AbsolutelyContinuous.rfl

lemma actualCantorMass_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):actualCantorMass μ n S=0:=
  HdiffusePart_null _ _ S hS

lemma submeasure_singular_le_part {d:ℕ} {μ ν:Measure (BVSpace d)} [IsFiniteMeasure μ]
    (hν:ν≤μ) (hSing:ν⟂ₘ volume):ν≤μ.singularPart volume:=by
  obtain ⟨S,hSm,hS,hV⟩:=hSing
  have hEq:ν.restrict Sᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hS)
  have hAC:actualACMass μ Sᶜ=0:=actualACMass_ac μ hV
  have hA0:(actualACMass μ).restrict Sᶜ=0:=Measure.restrict_eq_zero.mpr hAC
  calc
    ν=ν.restrict Sᶜ:=hEq.symm
    _≤μ.restrict Sᶜ:=Measure.restrict_mono (le_refl _) hν
    _=(actualACMass μ+μ.singularPart volume).restrict Sᶜ:=by rw [actualACMass,Measure.rnDeriv_add_singularPart]
    _=(μ.singularPart volume).restrict Sᶜ:=by rw [Measure.restrict_add,hA0,zero_add]
    _≤_:=Measure.restrict_le_self

lemma actualCantorMass_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ) (hSing:ν⟂ₘ volume)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):ν≤ actualCantorMass μ n:=
  HdiffusePart_maximal _ _ ν (submeasure_singular_le_part hν hSing) hH

/-- Canonical actual Cantor variation is invariant under absolute value. -/
theorem actualCantorMass_absolute_eq {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume)
    (G:PolarGradient univ u) (H:PolarGradient univ (fun y=>|u y|)):
    haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
    haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
    actualCantorMass G.mass n=actualCantorMass H.mass n:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let S:=strongContinuityLocus u
  have he:=absolute_mass_eq_strongLocus hu G H
  apply le_antisymm
  · apply actualCantorMass_maximal H.mass n _ ?_ (actualCantorMass_singular G.mass n) (actualCantorMass_null G.mass n)
    let ν:=actualCantorMass G.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null G.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤ G.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le G.mass n)
      _=H.mass.restrict S:=he
      _≤_:=Measure.restrict_le_self
  · apply actualCantorMass_maximal G.mass n _ ?_ (actualCantorMass_singular H.mass n) (actualCantorMass_null H.mass n)
    let ν:=actualCantorMass H.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null H.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤ H.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le H.mass n)
      _=G.mass.restrict S:=he.symm
      _≤_:=Measure.restrict_le_self

end
end R136

end

/-! ## R136.ActualApproxUpper -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- True approximate upper limit, defined by the vanishing density of
superlevel sets (including extended values). -/
def actualApproxUpperRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):EReal :=
  sInf {z:EReal | ∃ t:ℝ,z=(t:EReal) ∧ strongApproxValue (superlevelIndicator u t) x 0}

lemma strongApproxValue_error_domination {d:ℕ} {u w:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) {x:BVSpace d} {L M C:ℝ} (hC:0≤ C)
    (hL:strongApproxValue u x L) (herr:∀y,|w y-M|≤ C*|u y-L|):
    strongApproxValue w x M:=by
  unfold strongApproxValue at *
  have H:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hL)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>zero_le) 
  intro r
  change posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r≤ ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r
  have hm : AEMeasurable (fun y => ENNReal.ofReal |u y-L|) volume := by
    have H : AEMeasurable (fun y => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) y|) volume :=
      (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
    exact H.congr (Eventually.of_forall (fun y => by simp only [Pi.sub_apply]))
  rw [←posAvg_mul_const hm]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |w y-M|≤ ENNReal.ofReal C*ENNReal.ofReal |u y-L|
  rw [←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (herr y)

lemma strongApprox_superlevel_zero {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:L< t):
    strongApproxValue (superlevelIndicator u t) x 0:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t< u y
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_pos (by linarith:0< u y-L)] using (by linarith: t-L≤ u y-L)
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)

lemma strongApprox_superlevel_one {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:t< L):
    strongApproxValue (superlevelIndicator u t) x 1:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t< u y
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_neg (by linarith: u y-L<0)] using (by linarith:L-t≤-(u y-L))

theorem actualApproxUpper_eq_strong {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):actualApproxUpperRep u x=(L:EReal):=by
  unfold actualApproxUpperRep
  apply le_antisymm
  · by_contra! HH
    obtain ⟨t,hLt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:L< t:=EReal.coe_lt_coe_iff.mp hLt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,strongApprox_superlevel_zero hu hL hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! ht
    have hone:=strongApprox_superlevel_one hu hL ht
    have H:=strongApproxValue_order (superlevelIndicator_locallyIntegrable hu t) (fun _=>le_rfl) hone hzero
    norm_num at H
end
end R136

end

/-! ## R136.ActualR136TheoremOne -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Theorem 1.1, Cantor Contact and Maximal Functions of BV Data.
All dimensions d=n+1, all positive apertures, all actual real integrable
BV inputs; uniform quantitative dyadic detachment and strict contact
for the canonical diffuse singular variation. The BV decomposition's
remaining classical jump identification is separate. -/
theorem actual_R136_theorem_1_1 {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u),
      haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
      ∃ H:PolarGradient univ (fun y=>|u y|),
        haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
        (∀ᵐ x ∂(actualACMass H.mass+actualCantorMass H.mass n),
        (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α (fun y=>|u y|) (dyadicRadius k) x-
          actualPreciseRep (fun y=>|u y|) x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(H.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop) ∧
        (∀ᵐ x ∂actualCantorMass G.mass n,
         actualApproxUpperRep (fun y=>|u y|) x < (posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal)):=by
  obtain ⟨η,hη,HH⟩:=actual_diffuse_detachment_limsup (n:=n) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨H,_⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  refine ⟨H,?_,?_⟩
  · exact HH _ hu.abs H _ _ (actualACMass_le _) (actualCantorMass_le _ _) (actualACMass_ac _) (actualCantorMass_null _ _)
  · let ν:=actualCantorMass G.mass n
    have hs:=actual_diffuse_absolute_strict_contact α hα hu G ν (actualCantorMass_le _ _) (actualCantorMass_null _ _)
    filter_upwards [hs,actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null _ _)] with x hx hS
    obtain ⟨L,hL⟩:=hS
    rw [strongApproxValue_eq_preciseRep hu x hL] at hx
    rw [actualApproxUpper_eq_strong hu.abs.locallyIntegrable (strongApproxValue_abs hL)]
    have HH:((ENNReal.ofReal |L|:ℝ≥0∞):EReal)<(posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal):=by exact_mod_cast hx
    simpa only [EReal.coe_ennreal_ofReal,max_eq_left (abs_nonneg L)] using HH

end
end R136

end

/-! ## R136.BVRestriction -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real Function
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 600000

/-- Restrict the actual distributional gradient to an open subregion. The
support condition is applied to the actual test function, not an abstract
variation operator. -/
def restrictPolar {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ} (G:PolarGradient D u)
    (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D):PolarGradient A u where
  mass:=G.mass.restrict A
  finite:=(Measure.restrict_le_self (s:=A) (μ:=G.mass) univ).trans_lt G.finite
  supported:=by rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  polar:=G.polar
  polar_measurable:=G.polar_measurable
  polar_unit:=ae_restrict_of_ae G.polar_unit
  ibp:=by
    intro φ hφ hK hsupp v
    rw [G.ibp φ hφ hK (hsupp.trans hAD) v,←integral_indicator hA]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hφ0:φ x=0:=by
        by_contra h
        exact hx (hsupp (subset_closure (mem_support.mpr h)))
      change φ x*@inner ℝ _ _ (G.polar x) v=0
      rw [hφ0,zero_mul]

lemma restrictPolar_mass_eq {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (A:Set (BVSpace d)) (hA:MeasurableSet A) (hAD:A⊆D) (B:Set (BVSpace d))
    (hB:MeasurableSet B):
    (restrictPolar G A hA hAD).mass B=G.mass (B∩A) :=
  Measure.restrict_apply hB

lemma actualBVOn_of_actualBV {d:ℕ} {u:BVSpace d→ℝ} (h:ActualBV u)
    (D:Set (BVSpace d)) (hD:MeasurableSet D):ActualBVOn D u := by
  obtain ⟨hu,⟨G⟩⟩:=h
  exact ⟨hu.locallyIntegrable.locallyIntegrableOn D,⟨restrictPolar G D hD (subset_univ _)⟩⟩

/-- For concrete polar gradients the size of a directional test action is
bounded by the actual mass times the supremum of the test and direction norm. -/
lemma distribution_test_mass_bound {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hS:tsupport φ⊆D) {B:ℝ} (hB:0≤ B) (hb:∀ x,‖φ x‖≤ B)
    (v:BVSpace d):
    |∫ x,u x*fderiv ℝ φ x v ∂volume|≤ B*‖v‖*(G.mass univ).toReal := by
  have h:=G.ibp φ hφ hK hS v
  rw [← abs_neg, h,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have he:(∫ _x:BVSpace d,B*‖v‖ ∂G.mass)=B*‖v‖*(G.mass univ).toReal:=by rw [integral_const,smul_eq_mul,Measure.real_def,mul_comm]
  rw [← he]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (integrable_const _)
  filter_upwards [G.polar_unit] with x hx
  rw [norm_mul]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul,←Real.norm_eq_abs] at H
  exact mul_le_mul (hb x) H (norm_nonneg _) hB

end
end R136

end

/-! ## R136.BVCutoffPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma compact_cutoff_integrable {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hφ:Continuous φ) (hK:HasCompactSupport φ):Integrable (fun x=>φ x*u x) volume:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport φ) ?_).mp
  · exact (hu.integrableOn_isCompact hK).bdd_mul (c:=B) hφ.aestronglyMeasurable.restrict (Filter.Eventually.of_forall (hB))
  · intro x hx
    exact subset_tsupport _ (show φ x≠0 by
      intro hz
      exact hx (by simp [hz]))

/-- True global finite variation for a compact smooth cutoff of any locally
integrable function with an actual finite distributional gradient. -/
theorem actualBV_compact_cutoff {d:ℕ} {u φ:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ):∃ H:PolarGradient univ (fun x=>φ x*u x),True:=by
  let w:=fun x=>φ x*u x
  have hw:Integrable w volume:=compact_cutoff_integrable hu hφ.continuous hK
  obtain ⟨A,hA⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hA0:0≤ A:=(norm_nonneg (φ 0)).trans (hA 0)
  let D (i:Fin d):ℝ:=∫ x,|u x*fderiv ℝ φ x (EuclideanSpace.single i 1)|
  let C (i:Fin d):ℝ:=A*(G.mass univ).toReal+D i
  have hD (i:Fin d):0≤ D i:=integral_nonneg fun _=>abs_nonneg _
  obtain ⟨H,_⟩:=actualGradient_of_sup_actions w hw.locallyIntegrable C
    (fun i=>add_nonneg (mul_nonneg hA0 ENNReal.toReal_nonneg) (hD i)) (by
      intro i ψ B hB hBound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      let h:=fun x:BVSpace d=>φ x*ψ.1 x
      have hh:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) h:=hφ.mul ψ.2.1
      have hhK:HasCompactSupport h:=hK.mul_right
      have hprod:∀ x,fderiv ℝ h x v=φ x*fderiv ℝ ψ.1 x v+ψ.1 x*fderiv ℝ φ x v:=by
        intro x
        unfold h
        rw [fderiv_fun_mul (hφ.differentiable (by norm_num) x) (ψ.2.1.differentiable (by norm_num) x)]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      have hI:Integrable (fun x=>w x*fderiv ℝ ψ.1 x v) volume:=
        local_test_product_integrable hw.locallyIntegrable ψ.1 (ψ.2.1.of_le (by norm_num)) ψ.2.2 v
      have hJ:Integrable (fun x=>u x*fderiv ℝ φ x v) volume:=
        local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v
      have hJ':Integrable (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v)) volume:=
        hJ.bdd_mul (c:=B) ψ.2.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs] using hBound x))
      have hE: (∫ x,u x*fderiv ℝ h x v)=(∫ x,w x*fderiv ℝ ψ.1 x v)+(∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)):=by
        rw [←integral_add hI hJ']
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change u x*fderiv ℝ h x v=w x*fderiv ℝ ψ.1 x v+ψ.1 x*(u x*fderiv ℝ φ x v)
        rw [hprod]
        unfold w
        ring
      have hT:=distribution_test_mass_bound G h hh hhK (subset_univ _) (B:=A*B) (mul_nonneg hA0 hB)
        (fun x=>by rw [show h x=φ x*ψ.1 x by rfl,norm_mul];exact mul_le_mul (hA x) (by simpa only [Real.norm_eq_abs] using hBound x) (norm_nonneg _) hA0) v
      rw [hv,mul_one,hE] at hT
      have hJbound:|∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)|≤ B*D i:=by
        calc
          _≤∫ x,‖ψ.1 x*(u x*fderiv ℝ φ x v)‖:=by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x=>ψ.1 x*(u x*fderiv ℝ φ x v))
          _≤∫ x,B*|u x*fderiv ℝ φ x v|:=by
            apply integral_mono hJ'.norm (hJ.abs.const_mul B)
            intro x
            change ‖ψ.1 x*(u x*fderiv ℝ φ x v)‖≤ B*|u x*fderiv ℝ φ x v|
            rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)
          _=B*D i:=integral_const_mul _ _
      change |-(∫ x,w x*fderiv ℝ ψ.1 x v)|≤ C i*B
      rw [abs_neg]
      let X:ℝ:=∫ x,w x*fderiv ℝ ψ.1 x v
      let Y:ℝ:=∫ x,ψ.1 x*(u x*fderiv ℝ φ x v)
      change |X|≤ C i*B
      have hXY:|X|≤|X+Y|+|Y|:=by
        calc
          _=|(X+Y)-Y|:=by rw [add_sub_cancel_right]
          _≤|X+Y|+|Y|:=abs_sub _ _
      unfold C
      nlinarith [hT,hJbound])
  exact ⟨H,trivial⟩

lemma strongApproxValue_of_eventuallyEq {d:ℕ} {u w:BVSpace d→ℝ}
    {x:BVSpace d} {L:ℝ} (he:u=ᶠ[𝓝 x]w)
    (hL:strongApproxValue u x L):strongApproxValue w x L:=by
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp he
  unfold strongApproxValue at *
  apply hL.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  congr 1
  apply setLIntegral_congr_fun measurableSet_ball
  intro y hy
  change ENNReal.ofReal |u y-L| = ENNReal.ofReal |w y-L|
  rw [hE (ball_subset_ball hr.2.le hy)]

theorem actualBV_diffuse_local_strongApprox_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,∃ L:ℝ,strongApproxValue u x L:=by
  have HA(k:ℕ):∀ᵐ x ∂ν,x∈ball (0:BVSpace (n+1)) (k+1:ℝ)→∃ L:ℝ,strongApproxValue u x L:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:BVSpace (n+1)) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨H,_⟩:=actualBV_compact_cutoff hu G hφ hK
    have hI:=compact_cutoff_integrable hu hφ.continuous hK
    filter_upwards [actualBV_diffuse_strongApprox_ae hI H ν hH] with x hx hxB
    obtain ⟨L,hL⟩:=hx
    refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
    filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
    change φ y*u y=u y
    rw [hOne y (ball_subset_closedBall hy),one_mul]
  have H:=ae_all_iff.mpr HA
  filter_upwards [H] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖ 
  exact hx k (by simp only [mem_ball,dist_zero_right];linarith)

end
end R136

end

/-! ## R136.BVLocalStrongLocus -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma strongContinuityLocus_local_measurable {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume):MeasurableSet (strongContinuityLocus u):=by
  have hΦ(k:ℕ):∃φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ ∀ x∈closedBall (0:BVSpace d) ((k:ℝ)+1),φ x=1:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1))
      isOpen_univ (subset_univ _)
    exact ⟨φ,hφ,hK,hOne⟩
  choose Φ hΦdiff hΦK hΦOne using hΦ
  let w(k:ℕ):BVSpace d→ℝ:=fun y=>Φ k y*u y
  have hW(k:ℕ):Integrable (w k) volume:=compact_cutoff_integrable hu (hΦdiff k).continuous (hΦK k)
  have hEq:strongContinuityLocus u=⋃k:ℕ,ball (0:BVSpace d) ((k:ℝ)+1)∩strongContinuityLocus (w k):=by
    ext x
    constructor
    · rintro ⟨L,hL⟩
      obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
      have hx:x∈ball (0:BVSpace d) ((k:ℝ)+1):=by simp only [mem_ball,dist_zero_right];linarith
      refine mem_iUnion.mpr ⟨k,hx,L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      change u y=Φ k y*u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
    · intro hx
      obtain ⟨k,hk, L,hL⟩:=mem_iUnion.mp hx
      refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hk] with y hy
      change Φ k y*u y=u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
  rw [hEq]
  exact MeasurableSet.iUnion (fun k=>measurableSet_ball.inter (strongContinuityLocus_measurable (hW k)))

end
end R136

end

/-! ## R136.StepTraceCore -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual L¹ error of a nonnegative datum from the prescribed two-trace
half-space step, with finite values a≤ b. This encodes exactly the local
approximate jump model, not a conclusion about maximal traces. -/
def stepError {d:ℕ} (g:X d→ℝ) (a b:ℝ) (x e:X d) (y:X d):ℝ≥0∞:=
  ENNReal.ofReal |g y-(if y∈highHalf x e then b else a)|

lemma stepError_measurable {d:ℕ} {g:X d→ℝ} (hg:Measurable g) (a b:ℝ) (x e:X d):
    Measurable (stepError g a b x e):=by
  unfold stepError
  exact (hg.sub (measurable_const.ite (measurableSet_highHalf x e) measurable_const)).abs.ennreal_ofReal

lemma stepData_eq_ofReal {d:ℕ} {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y=
    ENNReal.ofReal (if y∈highHalf x e then b else a) := by
  unfold stepData
  by_cases hy:y∈highHalf x e
  · rw [if_pos hy,indicator_of_mem hy,mul_one,add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal hab)]
  · rw [if_neg hy,indicator_of_notMem hy,mul_zero,add_zero]

lemma data_le_step_add_error {d:ℕ} {g:X d→ℝ} {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (y:X d):
    ENNReal.ofReal (g y)≤ stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,
    ← ENNReal.ofReal_add (by split_ifs <;> linarith) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [le_abs_self (g y-(if y∈highHalf x e then b else a))]

lemma step_le_data_add_error {d:ℕ} {g:X d→ℝ} (hn:∀ y,0≤ g y) {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y≤ ENNReal.ofReal (g y)+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,← ENNReal.ofReal_add (hn y) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [neg_le_abs (g y-(if y∈highHalf x e then b else a))]

lemma stepError_scaling_tends {d:ℕ} {err:X d→ℝ≥0∞} {x:X d}
    (hE:Tendsto (fun r:ℝ=>posBallAvg err x r) (𝓝[>] 0) (𝓝 0)) {K:ℝ} (hK:0< K):
    Tendsto (fun r:ℝ=>posBallAvg err x (K*r)) (𝓝[>] 0) (𝓝 0) := by
  have hS:Tendsto (fun r:ℝ=>K*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc:ContinuousAt (fun r:ℝ=>K*r) 0:=continuousAt_const.mul continuousAt_id
      simpa using hc.continuousWithinAt.tendsto
    · have he:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
      exact he.mono fun _ hr=>mul_pos hK hr
  exact hE.comp hS

lemma posBallAvg_shifted_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (err:X d→ℝ≥0∞)
    (x y:X d) {r:ℝ} (hr:0< r) (hxy:dist y x≤α*r):
    posBallAvg err y r≤ ENNReal.ofReal ((1+α)^d)*posBallAvg err x ((1+α)*r) := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y< r from hz]
  have H:=posBallAvg_dilate_compare err hr hs hB
  rwa [show (1+α)*r/r=1+α by field_simp] at H

/-- At any genuine L¹ approximate step point the actual full-radius maximal
value is at least a+(b−a) p_alpha. All centers and all radii are retained. -/
theorem step_model_contact_lower {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hn:∀ y,0≤ g y) (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
      ≤ posMax α (fun y=>ENNReal.ofReal (g y)) x := by
  let L:=ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hEt:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp
      (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa [Function.comp_def] using H
  have hT:Tendsto (fun r:ℝ=>U+K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 U) :=by
    simpa using tendsto_const_nhds.add hEt
  apply ge_of_tendsto hT
  have hpos:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
  filter_upwards [hpos] with r hr
  let y:=x+(α*r)•e
  have hxy:dist y x≤α*r:=by
    unfold y
    rw [dist_eq_norm,show x+(α*r)•e-x=(α*r)•e by abel,norm_smul,Real.norm_of_nonneg (mul_nonneg hα hr.le),he,mul_one]
  calc
    L=posBallAvg (stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e) y r :=
      (step_average_exact_shift _ _ x e he hr).symm
    _≤ posBallAvg (fun z=>ENNReal.ofReal (g z)+E z) y r:=
      posBallAvg_mono y r (step_le_data_add_error hn ha hab x e)
    _=posBallAvg (fun z=>ENNReal.ofReal (g z)) y r+posBallAvg E y r:=
      posBallAvg_add _ _ hg.ennreal_ofReal y r
    _≤ U+K*posBallAvg E x ((1+α)*r):=
      add_le_add (posAvg_le_max hr hxy) (posBallAvg_shifted_error hα E x y hr hxy)

end
end R136

end

/-! ## R136.StepTraceFinite -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma step_average_global_bound {d:ℕ} [Nonempty (Fin d)] {a b:ℝ≥0∞} (hab:a≤ b)
    (x y e:X d) {r:ℝ} (hr:0< r):
    posBallAvg (stepData a b x e) y r≤ b := by
  rw [step_ball_average a b x y e hr]
  calc
    a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e ≤ a+(b-a)*1 :=
      add_le_add_right (mul_le_mul_right (capRate_le_one _ _) _) _
    _ = b :=by rw [mul_one,add_tsub_cancel_of_le hab]

theorem step_model_finite_value {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y) (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ := by
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hE':Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa [Function.comp_def] using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds (by norm_num: (0:ℝ≥0∞)<1)))
  let B:=max (ENNReal.ofReal b+1) ((∫⁻ y,ENNReal.ofReal (g y))/(volume (ball x t)))
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤ :=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hB:B≠⊤:=by
    unfold B
    exact max_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by simp⟩)
      (ENNReal.div_ne_top hG (measure_ball_pos volume x ht0).ne')
  apply ne_top_of_le_ne_top (b:=B) hB
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with hy
  · by_cases hr:r< t
    · have hker:K*posBallAvg E x ((1+α)*r)<1:=ht ⟨hy.1,hr⟩
      calc
        posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤ posBallAvg (fun y=>P y+E y) y r:=
          posBallAvg_mono y r (data_le_step_add_error ha hab x e)
        _ = posBallAvg P y r+posBallAvg E y r:=posBallAvg_add _ _ (stepData_measurable _ _ x e) y r
        _≤ ENNReal.ofReal b+1:=add_le_add (step_average_global_bound (ENNReal.ofReal_le_ofReal hab) x y e hy.1)
          ((posBallAvg_shifted_error hα E x y hy.1 hy.2).trans hker.le)
        _≤ B:=le_max_left _ _
    · have hr':t≤ r:=le_of_not_gt hr
      unfold posBallAvg
      apply le_trans _ (le_max_right _ _)
      apply ENNReal.div_le_div
      · exact lintegral_mono' Measure.restrict_le_self le_rfl
      · rw [volume_ball_scale x ht0,volume_ball_scale y hy.1]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le hr' _)) _
  · exact bot_le

end
end R136

end

/-! ## R136.StepTraceUpper -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def upperTraceBound {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):ℝ≥0∞:=
  if y∈highHalf x e then max U b else U

lemma upperTraceBound_ge {d:ℕ} (U b:ℝ≥0∞) (x e y:X d):
    U≤ upperTraceBound U b x e y := by unfold upperTraceBound;split_ifs <;> simp

lemma step_average_le_traceBound {d:ℕ} [Nonempty (Fin d)] {α:ℝ} {a b U:ℝ≥0∞} (hab:a≤ b)
    (x y z e:X d) (he:‖e‖=1) {s:ℝ} (hs:0< s) (hzy:dist z y≤α*s)
    (hU:a+(b-a)*capRate α e≤ U):
    posBallAvg (stepData a b x e) z s≤ upperTraceBound U b x e y := by
  unfold upperTraceBound
  split_ifs with hh
  · exact (step_average_global_bound hab x z e hs).trans (le_max_right _ _)
  · have hh':@inner ℝ _ _ (y-x) e≤0:=le_of_not_gt hh
    exact (step_average_low_bound a b x y z e he hs hh' hzy).trans hU

lemma posAvg_intermediate_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hr:0< r) (hrs:r≤ s) (hxy:dist y x< r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ ENNReal.ofReal ((2+α)^d)*posBallAvg E x ((2+α)*s) := by
  have hs:0< s:=hr.trans_le hrs
  have hc:0<(2+α)*s:=by positivity
  have hB:ball z s⊆ball x ((2+α)*s):=by
    intro q hq
    change dist q x<(2+α)*s
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    nlinarith only [H,J,hxy,hzy,hrs,show dist q z< s from hq]
  have H:=posBallAvg_dilate_compare E hs hc hB
  rwa [show (2+α)*s/s=2+α by field_simp] at H

def localError {d:ℕ} (E:X d→ℝ≥0∞) (x:X d) (α r:ℝ):X d→ℝ≥0∞:=
  (ball x ((2+α)*r)).indicator E

lemma posAvg_small_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (E:X d→ℝ≥0∞)
    (x y z:X d) {r s:ℝ} (hs:0< s) (hsr:s< r) (hxy:dist y x< r) (hzy:dist z y≤α*s):
    posBallAvg E z s≤ ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y := by
  have hB:ball z s⊆ball x ((2+α)*r):=by
    intro q hq
    have H:=dist_triangle q z x
    have J:=dist_triangle z y x
    change dist q x<(2+α)*r
    nlinarith only [H,J,hxy,hzy,hsr,show dist q z< s from hq,mul_le_mul_of_nonneg_left hsr.le hα]
  have hE:posBallAvg E z s=posBallAvg (localError E x α r) z s:=by
    unfold posBallAvg
    congr 1
    apply setLIntegral_congr_fun measurableSet_ball
    exact fun q hq=>(indicator_of_mem (hB hq) E).symm
  rw [hE]
  exact posApertureAvg_le_centered hα _ hs y z hzy

lemma stepError_lintegral_local_finite {d:ℕ} {g:X d→ℝ} (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    {a b:ℝ} (ha:0≤ a) (hab:a≤ b) (x e:X d) (α r:ℝ):
    (∫⁻ y,localError (stepError g a b x e) x α r y)≠⊤ := by
  unfold localError
  rw [lintegral_indicator measurableSet_ball]
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hpt(y:X d):stepError g a b x e y≤ ENNReal.ofReal b+ENNReal.ofReal (g y):=by
    unfold stepError
    rw [←ENNReal.ofReal_add (ha.trans hab) (hn y)]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    split_ifs <;> constructor <;> linarith only [hn y,ha,hab]
  have hI:∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal b+ENNReal.ofReal (g y) =
      ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y in ball x ((2+α)*r),ENNReal.ofReal (g y)) := by
    rw [lintegral_add_left measurable_const,setLIntegral_const]
  refine ne_top_of_le_ne_top (b:=ENNReal.ofReal b*volume (ball x ((2+α)*r))+(∫⁻ y,ENNReal.ofReal (g y))) ?_ ?_
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,hG⟩
  · exact (lintegral_mono hpt).trans (hI.trans_le (add_le_add_right (lintegral_mono' Measure.restrict_le_self le_rfl) _))

theorem step_upper_bad_subset {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0<α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) :
    ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),
      {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        < posMax α (fun z=>ENNReal.ofReal (g z)) y} ⊆
      {y:X d|η< ENNReal.ofReal ((1+α)^d)*posMax 0 (localError (stepError g a b x e) x α r) y} := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let E:=stepError g a b x e
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  let K:=ENNReal.ofReal ((2+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hL:=step_model_contact_lower hα.le ha hab hg hn x e he hE
  have hUt:U≠⊤:=step_model_finite_value hα.le ha hab hg hi hn x e hE
  have hE':Tendsto (fun s:ℝ=>K*posBallAvg E x ((2+α)*s)) (𝓝[>] 0) (𝓝 0) := by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa [Function.comp_def] using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds hη))
  have hGU:U< U+η:=ENNReal.lt_add_right hUt hη.ne'
  have hS:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ((1+r/(α*t))^d)*U) 0:=
    (ENNReal.continuous_mul_const hUt).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add (continuousAt_id.div_const _)).pow d))
  have hS':∀ᶠ r:ℝ in 𝓝 (0:ℝ),ENNReal.ofReal ((1+r/(α*t))^d)*U< U+η:=
    hS.eventually (Iio_mem_nhds (by simpa using hGU))
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r ∧ r< t:=
    Ioo_mem_nhdsGT ht0
  filter_upwards [hS'.filter_mono nhdsWithin_le_nhds,hR] with r hsR hrR
  intro y hy
  change y∈ball x r ∧ B y+η< posMax α G y at hy
  have hxy:dist y x< r:=hy.1
  change η< ENNReal.ofReal ((1+α)^d)*posMax 0 (localError E x α r) y
  by_contra! hη'
  have hAll:posMax α G y≤ B y+η:=by
    unfold posMax posApertureAvg
    apply iSup_le;intro s;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hs:t≤ s
      · have H:=large_radius_control hα ht0 hs G x y z hz.2
        have hmono:ENNReal.ofReal ((1+dist y x/(α*t))^d)≤ ENNReal.ofReal ((1+r/(α*t))^d) :=by
          apply ENNReal.ofReal_le_ofReal
          have hden:0<α*t:=mul_pos hα ht0
          have hN:0≤1+dist y x/(α*t):=add_nonneg zero_le_one (div_nonneg dist_nonneg hden.le)
          apply pow_le_pow_left₀ hN _ _
          exact add_le_add_right (div_le_div_of_nonneg_right hxy.le hden.le) _
        exact H.trans ((mul_le_mul_left hmono U).trans (hsR.le.trans (add_le_add_left (upperTraceBound_ge _ _ _ _ _) _)))
      · have hP:posBallAvg P z s≤ B y:=step_average_le_traceBound
          (ENNReal.ofReal_le_ofReal hab) x y z e he hz.1 hz.2 hL
        have hG:posBallAvg G z s≤ posBallAvg P z s+posBallAvg E z s:=by
          apply (posBallAvg_mono z s (data_le_step_add_error ha hab x e)).trans_eq
          exact posBallAvg_add P E (stepData_measurable _ _ x e) z s
        by_cases hr:r≤ s
        · have H:=posAvg_intermediate_error hα.le E x y z hrR.1 hr hxy hz.2
          exact hG.trans (add_le_add hP (H.trans (ht ⟨hz.1,lt_of_not_ge hs⟩).le))
        · exact hG.trans (add_le_add hP ((posAvg_small_error hα.le E x y z hz.1 (lt_of_not_ge hr) hxy hz.2).trans hη'))
    · exact bot_le
  exact (not_lt_of_ge hAll hy.2)

end
end R136

end

/-! ## R136.ActualStepTraces -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem step_upper_trace_density {d:ℕ} (hd:0< d) {α a b:ℝ} (hα:0<α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        < posMax α (fun z=>ENNReal.ofReal (g z)) y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let K:=ENNReal.ofReal ((1+α)^d)
  let K':=ENNReal.ofReal ((2+α)^d)
  let C:ℝ≥0∞:=(3:ℝ≥0∞)^d*K*K'/η
  have hK:0< K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hK't:K'≠⊤:=ENNReal.ofReal_ne_top
  have hC:C≠⊤:=ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hKt) hK't) hη.ne'
  have hT:Tendsto (fun r:ℝ=>C*posBallAvg E x ((2+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa [Function.comp_def] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le)
  have he':∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
  filter_upwards [step_upper_bad_subset hα ha hab hg hi hn x e he hE hη,he'] with r hsub hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ B y+η< posMax α G y}
  have hs:0<(2+α)*r:=by positivity
  have hV:volume (ball x ((2+α)*r))=K'*volume (ball x r):=by
    rw [volume_ball_scale x hs,volume_ball_scale x hr,mul_pow,ENNReal.ofReal_mul (by positivity:0≤(2+α)^d),mul_assoc]
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hloc: (∫⁻ y,localError E x α r y) = posBallAvg E x ((2+α)*r)*volume (ball x ((2+α)*r)):=by
    unfold localError
    rw [lintegral_indicator measurableSet_ball,posAvg_mul_vol E x hs]
  have hsub':bad⊆ {y:X d|η/K< posMax 0 (localError E x α r) y}:=by
    intro y hy
    have H:=hsub hy
    change η< K*posMax 0 (localError E x α r) y at H
    exact (ENNReal.div_lt_iff (Or.inl hK.ne') (Or.inl hKt)).mpr (by simpa [mul_comm] using H)
  have hWeak:=centered_weak_11 hd (localError E x α r)
    (stepError_lintegral_local_finite hi hn ha hab x e α r)
    (ENNReal.div_pos hη.ne' hKt) (ENNReal.div_ne_top hηt hK.ne')
  have hInv:(η/K)⁻¹=η⁻¹*K:=by rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hη.ne') (Or.inl hηt),inv_inv]
  change volume bad/volume (ball x r)≤ C*posBallAvg E x ((2+α)*r)
  calc
    _≤((3:ℝ≥0∞)^d*(∫⁻ y,localError E x α r y)/(η/K))/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono hsub').trans hWeak) _
    _=((3:ℝ≥0∞)^d*(posBallAvg E x ((2+α)*r)*(K'*volume (ball x r)))/(η/K))/volume (ball x r):=by rw [hloc,hV]
    _ = _ := by
      unfold C
      simp only [div_eq_mul_inv] at hInv ⊢
      rw [hInv]
      calc
        _ = ((3:ℝ≥0∞)^d*K*K'*η⁻¹*posBallAvg E x ((2+α)*r))*
            (volume (ball x r)*(volume (ball x r))⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt,mul_one]

/-- The actual lower level of the maximal function is uniformly close to its
pointwise value on a neighborhood (the pointwise value is finite). -/
lemma lower_level_near {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (G:X d→ℝ≥0∞) (x:X d) (hU:posMax α G x≠⊤) {η:ℝ≥0∞} (hη:0<η):
    ∀ᶠ y in 𝓝 x,posMax α G x≤ posMax α G y+η := by
  by_cases hu:posMax α G x=0
  · exact Eventually.of_forall fun y=>by rw [hu];exact zero_le
  have hL:posMax α G x-η< posMax α G x:=ENNReal.sub_lt_self hU hu hη.ne'
  have hE:=posMax_lowerSemicontinuous hα G x (posMax α G x-η) hL
  exact hE.mono fun y hy=>tsub_le_iff_right.mp hy.le

theorem step_lower_trace_density {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤ a) (hab:a≤ b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤ g y)
    (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
      posMax α (fun z=>ENNReal.ofReal (g z)) y+η<
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  have hUt:U≠⊤:=step_model_finite_value hα ha hab hg hi hn x e hE
  obtain ⟨δ,hδ,hLo⟩:=Metric.mem_nhds_iff.mp (lower_level_near hα G x hUt hη)
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r ∧ r<δ:=Ioo_mem_nhdsGT hδ
  have hGae:∀ᵐ y ∂volume,G y≤ posMax α G y:=posMax_ge_input_ae hi hn hα
  have hT:Tendsto (fun r:ℝ=>η⁻¹*posBallAvg E x r) (𝓝[>] 0) (𝓝 0) :=by
    have H:=(ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hη.ne')).continuousAt.tendsto.comp hE
    simpa [Function.comp_def] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le)
  filter_upwards [hR] with r hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ posMax α G y+η< B y}
  let S:Set (X d):={y:X d|η≤ E y}
  have hsub:bad ≤ᵐ[volume] (ball x r ∩ S : Set (X d)):=by
    filter_upwards [hGae] with y hGy
    intro hy
    change y∈ball x r ∧ posMax α G y+η< B y at hy
    have hyδ:y∈ball x δ:=ball_subset_ball hr.2.le hy.1
    have hUlo:U≤ posMax α G y+η:=hLo hyδ
    refine ⟨hy.1,?_⟩
    change η≤ E y
    unfold B upperTraceBound at hy
    split_ifs at hy with hhigh
    · have hb:posMax α G y+η< ENNReal.ofReal b:=
        (lt_max_iff.mp hy.2).resolve_left (not_lt_of_ge hUlo)
      by_contra! h
      have hP:=step_le_data_add_error hn ha hab x e y
      rw [stepData_eq_ofReal ha hab,if_pos hhigh] at hP
      exact (not_lt_of_ge ((hP.trans (add_le_add hGy h.le))) ) hb
    · exact (not_lt_of_ge hUlo hy.2).elim
  have hM:=mul_meas_ge_le_lintegral (μ:=volume.restrict (ball x r))
    (stepError_measurable hg a b x e) η
  rw [Measure.restrict_apply (measurableSet_le measurable_const (stepError_measurable hg a b x e)),inter_comm] at hM
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr.1).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hM':volume (ball x r∩S)≤(∫⁻ y in ball x r,E y)/η:=
    (ENNReal.le_div_iff_mul_le (Or.inl hη.ne') (Or.inl hηt)).mpr (by simpa [S,E,mul_comm] using hM)
  change volume bad/volume (ball x r)≤η⁻¹*posBallAvg E x r
  calc
    _≤((∫⁻ y in ball x r,E y)/η)/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono_ae hsub).trans hM') _
    _=_:=by unfold posBallAvg;simp only [div_eq_mul_inv];ac_rfl

end
end R136

end

/-! ## R136.BVLipschitzPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000

lemma bv_gradient_measurable {d:ℕ} (f:BVSpace d→ℝ):Measurable (gradient f):=by
  unfold gradient
  exact ((InnerProductSpace.toDual ℝ (BVSpace d)).symm.continuous.measurable).comp (measurable_fderiv ℝ f)

lemma bv_gradient_norm {d:ℕ} (f:BVSpace d→ℝ) (x:BVSpace d):
    ‖gradient f x‖=‖fderiv ℝ f x‖:=by
  exact (InnerProductSpace.toDual ℝ (BVSpace d)).symm.norm_map _

lemma bv_gradient_inner {d:ℕ} (f:BVSpace d→ℝ) (x v:BVSpace d):
    @inner ℝ _ _ (gradient f x) v=fderiv ℝ f x v:=
  InnerProductSpace.toDual_symm_apply

lemma bv_gradient_compact_integrable {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):Integrable (gradient f) volume:=by
  have hK':HasCompactSupport (gradient f):=by
    apply hK.fderiv ℝ |>.mono
    intro x hx
    change gradient f x≠0 at hx
    change fderiv ℝ f x≠0
    intro hz
    apply hx
    unfold gradient
    rw [hz,map_zero]
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport (gradient f))).mp
  letI:IsFiniteMeasure (volume.restrict (tsupport (gradient f))):=isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
  apply (integrable_const (C:ℝ)).mono'
    (bv_gradient_measurable f).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [bv_gradient_norm]
  exact norm_fderiv_le_of_lipschitz ℝ hL

lemma bv_lipschitz_ibp {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0} (hL:LipschitzWith C f)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    -(∫ x,f x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  have H:=hL.integral_lineDeriv_mul_eq (μ:=volume) hD hK v
  have H1:(∫ x,lineDeriv ℝ f x v*φ x)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
    apply integral_congr_ae
    filter_upwards [hL.ae_differentiableAt (μ:=volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,bv_gradient_inner,mul_comm]
  have H2:(∫ x,lineDeriv ℝ φ x (-v)*f x)= -(∫ x,f x*fderiv ℝ φ x v):=by
    simp_rw [(hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm _ (f _),integral_neg]
  exact H2.symm.trans (H.symm.trans H1)

/-- A genuine compactly supported Lipschitz function carries only the
Lebesgue absolutely continuous gradient, by Rademacher and exact IBP. -/
def compactLipschitzPolar {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):PolarGradient univ f:=
  densityPolar volume (gradient f) (bv_gradient_measurable f) (bv_gradient_compact_integrable hL hK)
    (fun φ hφ hφK v=>bv_lipschitz_ibp hL φ hφ hφK v)

lemma compactLipschitzPolar_ac {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):(compactLipschitzPolar hL hK).mass≪volume:=
  withDensity_absolutelyContinuous _ _

end
end R136

end

