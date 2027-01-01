module
public import R604.ActualGroupPositiveHL

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

def linePositiveBox {n:ℕ} (v:Ambient n) (r:ℝ) (g:Ambient n→ℝ≥0∞) (x:Ambient n):ℝ≥0∞:=
  (∫⁻t in Icc (-1:ℝ) 1,g (x-(r*t) • v) ∂volume)/2

theorem linePositiveBox_measurable {n:ℕ} (v:Ambient n) (r:ℝ)
    {g:Ambient n→ℝ≥0∞} (hg:Measurable g):Measurable (linePositiveBox v r g):=by
  unfold linePositiveBox
  apply Measurable.div_const
  have h:Measurable (fun p:Ambient n×ℝ=>(Icc (-1:ℝ) 1).indicator
        (fun t=>g (p.1-(r*t) • v)) p.2):=by
    have hEq:(fun p:Ambient n×ℝ=>(Icc (-1:ℝ) 1).indicator (fun t=>g (p.1-(r*t) • v)) p.2)=
        (Prod.snd ⁻¹' Icc (-1:ℝ) 1).indicator (fun p:Ambient n×ℝ=>g (p.1-(r*p.2) • v)):=by
      funext p
      by_cases hp:p.2∈Icc (-1:ℝ) 1
      · rw [indicator_of_mem hp,indicator_of_mem (show p∈Prod.snd ⁻¹' Icc (-1:ℝ) 1 from hp)]
      · rw [indicator_of_notMem hp,indicator_of_notMem (show p∉Prod.snd ⁻¹' Icc (-1:ℝ) 1 from hp)]
    rw [hEq]
    exact (hg.comp (by fun_prop)).indicator (measurableSet_Icc.preimage measurable_snd)
  have H:=h.lintegral_prod_right' (ν:=volume)
  convert H using 1
  funext x
  exact (lintegral_indicator measurableSet_Icc _).symm

theorem real_affine_box_lintegral {R:ℝ} (hR:0<R) (s:ℝ) {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    (∫⁻t in Icc (-1:ℝ) 1,g (s-R*t) ∂volume)/2=realBallAvg g s R:=by
  let a:ℝ→ℝ:=fun t=>s-R*t
  have ha:Measurable a:=by unfold a;fun_prop
  have hMap:volume.map a=ENNReal.ofReal R⁻¹ • (volume:Measure ℝ):=by
    have he:a=(fun t:ℝ=>s+t) ∘ (fun t:ℝ=>(-R)*t):=by funext t;dsimp [a];ring
    rw [he,←Measure.map_map (by fun_prop : Measurable (fun t:ℝ=>s+t)) (by fun_prop),Real.map_volume_mul_left (neg_ne_zero.mpr hR.ne'),
      Measure.map_smul,(measurePreserving_add_left volume s).map_eq,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hR)] <;> fun_prop
  have hPre:a ⁻¹' ball s R=Ioo (-1:ℝ) 1:=by
    ext t
    simp only [a,mem_preimage,Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos hR,mem_Ioo]
    rw [←abs_lt]
    exact mul_lt_iff_lt_one_right hR
  rw [←restrict_Ioo_eq_restrict_Icc,←hPre,←lintegral_indicator (measurableSet_ball.preimage ha)]
  have hEq:(a ⁻¹' ball s R).indicator (fun t=>g (s-R*t))=(ball s R).indicator g ∘ a:=by
    funext t
    by_cases ht:a t∈ball s R
    · rw [indicator_of_mem (show t∈a ⁻¹' ball s R from ht)]
      change g (a t)=(ball s R).indicator g (a t)
      rw [indicator_of_mem ht]
    · rw [indicator_of_notMem (show t∉a ⁻¹' ball s R from ht)]
      change 0=(ball s R).indicator g (a t)
      rw [indicator_of_notMem ht]
  rw [hEq]
  change ((∫⁻t, (ball s R).indicator g (a t) ∂volume)/2)=_
  rw [←lintegral_map (hg.indicator measurableSet_ball) ha,hMap,lintegral_smul_measure,lintegral_indicator measurableSet_ball,smul_eq_mul]
  unfold realBallAvg
  rw [ENNReal.ofReal_inv_of_pos hR,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (2:ℝ≥0∞)≠0)) (Or.inl (by norm_num : (2:ℝ≥0∞)≠⊤))]
  ac_rfl

theorem linePositiveBox_le_majorant (n:ℕ) (v:Ambient (n+1)) {r:ℝ} (hr:0<r)
    {g:Ambient (n+1)→ℝ≥0∞} (hg:Measurable g) (x:Ambient (n+1)):
    linePositiveBox v r g x≤groupLineMajorant n v g x:=by
  by_cases hv:v=0
  · subst v
    simp only [linePositiveBox,groupLineMajorant,if_pos rfl,smul_zero,sub_zero,lintegral_const,Measure.restrict_apply_univ,
      Real.volume_Icc,show (1:ℝ)-(-1)=2 by ring,ENNReal.ofReal_ofNat]
    rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]; simp
  · let u:=‖v‖⁻¹ • v
    have hvN:0<‖v‖:=norm_pos_iff.mpr hv
    have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvN),inv_mul_cancel₀ hvN.ne']
    let e:=directionSliceEquiv n u
    let p:=e.symm x
    have hX:e p=x:=e.apply_symm_apply x
    let R:=r*‖v‖
    have hR:0<R:=mul_pos hr hvN
    have hV:‖v‖ • u=v:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hvN.ne',one_smul]
    have hShift:∀t:ℝ,x-(r*t) • v=e (p.1-R*t,p.2):=by
      intro t
      rw [←hX,directionSliceEquiv_shift n hu]
      congr 1
      rw [←hV,smul_smul]
      congr 1
      unfold R
      ring
    unfold linePositiveBox
    simp_rw [hShift]
    rw [real_affine_box_lintegral hR p.1 (g:=fun a=>g (e (a,p.2))) (hg.comp (e.measurable.comp (measurable_id.prodMk measurable_const)))]
    unfold groupLineMajorant
    simp only [if_neg hv]
    change realBallAvg (fun a=>g (e (a,p.2))) p.1 R≤slicedHL (g ∘ e) p
    exact realCenteredHL_ball_average_le _ (hg.comp (e.measurable.comp (measurable_id.prodMk measurable_const))) _ hR

end
end R604
