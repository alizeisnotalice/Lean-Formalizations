module
public import R552.ActualAnalyticStripMinimum
public import R552.ActualComparisonFullStripSign
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial Bornology
open scoped ENNReal BigOperators ComplexConjugate

def RealAnalyticUpperSupport (f : ℂ→ℝ) (z : ℂ) : Prop :=
  ∃ F : ℂ→ℂ, AnalyticAt ℂ F z ∧ (F z).re=f z ∧
    ∀ᶠ w in 𝓝 z, f w≤(F w).re

theorem real_analytic_local_min_eq {F : ℂ→ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z)
    (hmin : ∀ᶠ w in 𝓝 z,(F z).re≤(F w).re) :
    ∀ᶠ w in 𝓝 z,(F w).re=(F z).re := by
  let G (w : ℂ) := Complex.exp (- F w)
  have hg : AnalyticAt ℂ G z := analyticAt_cexp.comp hF.neg
  have hmax : IsLocalMax (norm ∘ G) z := by
    filter_upwards [hmin] with w hw
    change ‖Complex.exp (-F w)‖≤‖Complex.exp (-F z)‖
    simp only [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp,neg_le_neg_iff]
    exact hw
  have H' := Complex.eventually_eq_of_isLocalMax_norm
    (hg.eventually_analyticAt.mono (fun w hw=>hw.differentiableAt)) hmax
  filter_upwards [H'] with w hw
  have hh := congrArg norm hw
  change ‖Complex.exp (-F w)‖=‖Complex.exp (-F z)‖ at hh
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Complex.neg_re] at hh
  exact neg_inj.mp (Real.exp_injective hh)

theorem real_support_strict_min_impossible {f : ℂ→ℝ} {z : ℂ}
    (hF : RealAnalyticUpperSupport f z) {ε : ℝ} (hε : 0<ε)
    (hmin : ∀ᶠ w in 𝓝 z,f z-ε*z.re^2≤f w-ε*w.re^2) : False := by
  obtain ⟨F,hA,hEq,hU⟩ := hF
  let G (w : ℂ) := F w-(ε:ℂ)*w^2+(2*ε*z.im:ℝ)*Complex.I*w
  have hG : AnalyticAt ℂ G z := (hA.sub (analyticAt_const.mul (analyticAt_id.pow 2))).add
    ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)
  have hGre (w : ℂ) : (G w).re=(F w).re-ε*w.re^2+ε*(w.im-z.im)^2-ε*z.im^2 := by
    unfold G
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,pow_two]
    ring
  have hg : ∀ᶠ w in 𝓝 z,(G z).re≤(G w).re := by
    filter_upwards [hmin,hU] with w hw hu
    rw [hGre,hGre,hEq]
    nlinarith [mul_nonneg hε.le (sq_nonneg (w.im-z.im))]
  have hE := real_analytic_local_min_eq hG hg
  have hbad : ∀ᶠ w in 𝓝 z,w.im=z.im := by
    filter_upwards [hmin,hU,hE] with w hm hu he
    rw [hGre,hGre,hEq] at he
    have H : ε*(w.im-z.im)^2≤0 := by nlinarith
    by_contra h
    exact (not_lt_of_ge H) (mul_pos hε (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp hbad
  let w := z+(r/2:ℝ)*Complex.I
  have hw : w∈Metric.ball z r := by
    rw [Metric.mem_ball,dist_eq_norm,show w-z=(r/2:ℝ)*Complex.I by unfold w; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,abs_of_pos (show 0<r/2 by positivity),mul_one]
    linarith
  have he := hd hw
  change w.im=z.im at he
  simp only [w,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_one,zero_mul,add_zero] at he
  linarith

theorem real_support_minimum_bounded {U : Set ℂ} (ho : IsOpen U) (hb : IsBounded U)
    {f : ℂ→ℝ} (hf : ContinuousOn f U) {ε : ℝ} (hε : 0<ε)
    (hSupp : ∀ z∈U,RealAnalyticUpperSupport (fun w=>f w+ε*w.re^2) z)
    (hbd : ∀ v∈closure U,v∉U → ∀ δ>0,∀ᶠ w in 𝓝[U] v,-δ≤f w)
    {z : ℂ} (hz : z∈U) : 0≤f z := by
  by_contra! hneg
  let c := f z/2
  have hc : c<0 := by dsimp [c]; linarith
  let V := U∩{w | f w<c}
  have hV : V⊆U := inter_subset_left
  have hzV : z∈V := ⟨hz,by change f z<c; dsimp [c]; linarith⟩
  have hVo : IsOpen V := hf.isOpen_inter_preimage ho isOpen_Iio
  have hclosure : closure V⊆U := by
    intro v hv
    by_contra hvU
    have h1 := hbd v (closure_mono hV hv) hvU (-c/2) (by linarith)
    have h2 := h1.filter_mono (nhdsWithin_mono _ hV)
    haveI : NeBot (𝓝[V] v) := mem_closure_iff_nhdsWithin_neBot.mp hv
    obtain ⟨w,hw,hw'⟩ := (h2.and self_mem_nhdsWithin).exists
    have hh : f w<c := hw'.2
    linarith
  have hK : IsCompact (closure V) := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,(hb.subset hV).closure⟩
  obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn ⟨z,subset_closure hzV⟩ (hf.mono hclosure)
  have hvV : v∈V := by
    refine ⟨hclosure hv,?_⟩
    have H := hmin (subset_closure hzV)
    change f v≤f z at H
    change f v<c
    dsimp [c]
    linarith
  have hmin' : ∀ᶠ w in 𝓝 v,f v≤f w :=
    (show ∀ᶠ w in 𝓝 v,w∈V from hVo.mem_nhds hvV).mono (fun w hw=>hmin (subset_closure hw))
  apply real_support_strict_min_impossible (hSupp v (hV hvV)) hε
  filter_upwards [hmin'] with w hw
  linarith

theorem realSupport_strip_minimum {f : ℂ→ℝ} (hf : ContinuousOn f comparisonHalfStrip)
    {L : ℝ} (hL : ∀ z∈comparisonHalfStrip,-L≤f z)
    (hSupp : ∀ z∈comparisonHalfStrip,RealAnalyticUpperSupport f z)
    (hbd : ∀ v∈closure comparisonHalfStrip,v∉comparisonHalfStrip →
      ∀ δ>0,∀ᶠ w in 𝓝[comparisonHalfStrip] v,-δ≤f w)
    {z : ℂ} (hz : z∈comparisonHalfStrip) : 0≤f z := by
  by_contra! hneg
  let P (w : ℂ) := (stripBarrier 0 Real.pi w).re+(stripCornerBarrier w).re+Real.pi^2-w.re^2
  have hP (w : ℂ) (hw : w∈comparisonHalfStrip) : 0≤P w := by
    unfold P
    nlinarith [stripBarrier_pos Real.pi_pos ⟨hw.1.le,hw.2.le⟩,
      stripCornerBarrier_nonnegative hw,mul_nonneg (sub_nonneg.mpr hw.2.le) (show 0≤Real.pi+w.re by linarith [hw.1,Real.pi_pos])]
  let ε := -f z/(2*(P z+1))
  have hε : 0<ε := div_pos (neg_pos.mpr hneg) (by linarith [hP z hz])
  obtain ⟨Y,hY⟩ := stripBarrier_horiz_grows Real.pi_pos (L/ε)
  let D := max 1 (max Y |z.im|)+1
  let U := comparisonHalfStrip∩{w:ℂ| |w.im|<D}
  have hU : U⊆comparisonHalfStrip := inter_subset_left
  have hUo : IsOpen U := comparisonHalfStrip_open.inter (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hzU : z∈U := ⟨hz,by change |z.im|<D; dsimp [D]; linarith [(le_max_right Y |z.im|).trans (le_max_right (1:ℝ) (max Y |z.im|))]⟩
  have hUstrip (w : ℂ) (hw : w∈closure U) : w.re∈Icc 0 Real.pi :=
    (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (fun v hv => ⟨(hU hv).1.le,(hU hv).2.le⟩) hw
  have hUD (w : ℂ) (hw : w∈closure U) : |w.im|≤D :=
    (isClosed_le Complex.continuous_im.abs continuous_const).closure_subset_iff.mpr
      (show U⊆{w : ℂ | |w.im|≤D} from fun v hv => (show |v.im|<D from hv.2).le) hw
  have hb : IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0:ℂ)]
    refine ⟨Real.pi+D,?_⟩
    intro w hw
    have H := hUstrip w (subset_closure hw)
    have hi := hUD w (subset_closure hw)
    exact mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_nonneg H.1]; linarith [H.2]))
  let g (w : ℂ) := f w+ε*P w
  have hPc : ContinuousOn P comparisonHalfStrip := by
    unfold P
    exact ((Complex.continuous_re.comp_continuousOn ((stripBarrier_analytic 0 Real.pi).mono (subset_univ _)).continuousOn).add
       (Complex.continuous_re.comp_continuousOn stripCornerBarrier_analytic.continuousOn)).add continuousOn_const |>.sub
       (Complex.continuous_re.pow 2).continuousOn
  have hg : ContinuousOn g U := (hf.add (continuousOn_const.mul hPc)).mono hU
  have hgs (w : ℂ) (hw : w∈U) : RealAnalyticUpperSupport (fun v=>g v+ε*v.re^2) w := by
    obtain ⟨F,hF,hEq,hS⟩ := hSupp w (hU hw)
    let H (v : ℂ) := F v+(ε:ℂ)*(stripBarrier 0 Real.pi v+stripCornerBarrier v+(Real.pi^2:ℝ))
    have hHr (v : ℂ) : (H v).re=(F v).re+ε*P v+ε*v.re^2 := by
      unfold H P
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    refine ⟨H,hF.add (analyticAt_const.mul (((stripBarrier_analytic 0 Real.pi) w (mem_univ _)).add
      (stripCornerBarrier_analytic w (hU hw)) |>.add analyticAt_const)),?_,?_⟩
    · rw [hHr,hEq]
    · filter_upwards [hS] with v hv
      rw [hHr]; unfold g; linarith
  have hgb : ∀ v∈closure U,v∉U → ∀ δ>0,∀ᶠ w in 𝓝[U] v,-δ≤g w := by
    intro v hv hvU δ hδ
    by_cases hvs : v∈comparisonHalfStrip
    · have heq : |v.im|=D := le_antisymm (hUD v hv) (le_of_not_gt (fun h=>hvU ⟨hvs,h⟩))
      have hB := hY v (hUstrip v hv) (by rw [heq]; dsimp [D]; linarith [(le_max_left Y |z.im|).trans (le_max_right (1:ℝ) (max Y |z.im|))])
      have hGpos : 0≤g v := by
        unfold g P
        have H := (div_le_iff₀ hε).mp hB
        have hq : 0≤Real.pi^2-v.re^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hvs.2.le) (show 0≤Real.pi+v.re by linarith [hvs.1,Real.pi_pos])]
        nlinarith [hL v hvs,mul_nonneg hε.le hq,mul_nonneg hε.le (stripCornerBarrier_nonnegative hvs)]
      have hGc : ContinuousAt g v := ((hf.add (continuousOn_const.mul hPc)) v hvs).continuousAt (comparisonHalfStrip_open.mem_nhds hvs)
      exact ((hGc.tendsto.eventually_const_lt (show -δ<g v by linarith)).filter_mono nhdsWithin_le_nhds).mono (fun _ hw=>hw.le)
    · have h1 := hbd v (closure_mono hU hv) hvs δ hδ
      filter_upwards [h1.filter_mono (nhdsWithin_mono _ hU),self_mem_nhdsWithin] with w hw hwU
      unfold g
      nlinarith [mul_nonneg hε.le (hP w (hU hwU))]
  have H := real_support_minimum_bounded hUo hb hg hε hgs hgb hzU
  have hR : ε*P z≤ -f z/2 := by
    unfold ε
    have hp : 0<P z+1 := by linarith [hP z hz]
    field_simp [hp.ne']
    nlinarith [hP z hz]
  unfold g at H
  linarith

end R552
