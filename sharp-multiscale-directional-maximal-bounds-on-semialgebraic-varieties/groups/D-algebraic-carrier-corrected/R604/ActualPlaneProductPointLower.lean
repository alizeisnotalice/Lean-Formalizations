module
public import R604.ActualPlaneProductInput
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_plane_product_average_eq {a b:ℕ}{v:Ambient b}(hv:‖v‖=1)
    {P:PlaneMatrix (a+b)}
    (hR:planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})
    (R:ℝ)(f:Ambient (a+b)→ℂ)(hf:Measurable f)(x:Ambient (a+b)):
    planeAverage (a+1) P R f x=(R^(a+1))⁻¹*
      ∫t in ball (0:Ambient (a+1)) R,‖f (x-actualPlaneProductEmbed v t)‖:=by
  unfold planeAverage
  rw [inter_comm (planeRange P),←Measure.restrict_restrict measurableSet_ball,
    ←actualPlaneProductEmbed_measure hv hR]
  congr 1
  let E:=actualPlaneProductEmbed (a:=a) v
  have hE:(E ⁻¹' ball (0:Ambient (a+b)) R)=ball (0:Ambient (a+1)) R:=by
    ext t
    have h0:E 0=0:=by
      unfold E actualPlaneProductEmbed
      simp only [map_zero,Prod.fst_zero,Prod.snd_zero,PiLp.zero_apply,zero_smul]
      ext i;induction i using Fin.addCases <;> simp [concatAmbient]
    simp only [mem_preimage,mem_ball,←h0]
    rw [(actualPlaneProductEmbed_isometry (a:=a) hv).dist_eq]
  have hM:Measurable E:=(actualPlaneProductEmbed_isometry (a:=a) hv).continuous.measurable
  have hG:Measurable (fun h:Ambient (a+b)=>‖f (x-h)‖):=(hf.comp (by fun_prop)).norm
  rw [setIntegral_map measurableSet_ball hG.aestronglyMeasurable hM.aemeasurable,hE]

theorem actual_plane_product_rectangle {a b:ℕ}{v:Ambient b}(hv:‖v‖=1)
    (T:ℝ){r:ℝ}(hr:0<r){g:Ambient b→ℂ}(hg:Measurable g)(x:Ambient (a+b))
    (hx:‖(actualAmbientProduct a b x).1‖<T-r):
    volume (ball (0:Ambient a) r)*
      (∫⁻t in Ioo (-r) r,ENNReal.ofReal ‖g ((actualAmbientProduct a b x).2-t•v)‖)≤
      ∫⁻s in ball (0:Ambient (a+1)) (2*r),ENNReal.ofReal ‖actualPlaneProductInput T g
        (x-actualPlaneProductEmbed v s)‖:=by
  let Q:=ball (0:Ambient a) r×ˢIoo (-r) r
  let E:=actualAmbientRealProduct a
  let G:Ambient a×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖g ((actualAmbientProduct a b x).2-p.2•v)‖
  have hG:Measurable G:=(hg.comp (by fun_prop)).norm.ennreal_ofReal
  have hQ:MeasurableSet Q:=measurableSet_ball.prod measurableSet_Ioo
  have hSub:E ⁻¹' Q⊆ball (0:Ambient (a+1)) (2*r):=by
    intro s hs
    let p:=E s
    have hp:p∈Q:=hs
    have hS:s=concatAmbient p.1 (scalarPoint p.2):=by
      rw [←actualAmbientRealProduct_symm];simp [p,E]
    have hu:‖p.1‖<r:=by simpa [Metric.mem_ball,dist_zero_right] using hp.1
    have ht:|p.2|<r:=abs_lt.mpr hp.2
    rw [hS,Metric.mem_ball,dist_zero_right]
    have H:=actual_concat_norm_sq p.1 (scalarPoint p.2)
    rw [actual_scalarPoint_norm] at H
    have hp1:0≤‖p.1‖:=norm_nonneg _
    have hp2:0≤|p.2|:=abs_nonneg _
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0<r+‖p.1‖ by linarith),
      mul_pos (sub_pos.mpr ht) (show 0<r+|p.2| by linarith),
      norm_nonneg (concatAmbient p.1 (scalarPoint p.2))]
  have hI:(∫⁻p in Q,G p)=volume (ball (0:Ambient a) r)*
      (∫⁻t in Ioo (-r) r,ENNReal.ofReal ‖g ((actualAmbientProduct a b x).2-t•v)‖):=by
    change (∫⁻p in Q,G p ∂(volume:Measure (Ambient a)).prod volume)=_
    rw [←Measure.prod_restrict,lintegral_prod _ hG.aemeasurable]
    simp only [G,lintegral_const,Measure.restrict_apply_univ,mul_comm]
  rw [←hI,←(actualAmbientRealProduct_measure a).setLIntegral_comp_preimage hQ hG]
  have hEq:(∫⁻s in E ⁻¹' Q,G (E s))=
      ∫⁻s in E ⁻¹' Q,ENNReal.ofReal ‖actualPlaneProductInput T g (x-actualPlaneProductEmbed v s)‖:=by
    apply setLIntegral_congr_fun (hQ.preimage E.continuous.measurable)
    intro s hs
    let p:=E s
    have hp:p∈Q:=hs
    have hS:s=concatAmbient p.1 (scalarPoint p.2):=by rw [←actualAmbientRealProduct_symm];simp [p,E]
    have hu:‖p.1‖<r:=by simpa [Metric.mem_ball,dist_zero_right] using hp.1
    change G (E s)=ENNReal.ofReal ‖actualPlaneProductInput T g (x-actualPlaneProductEmbed v s)‖
    nth_rw 2 [hS]
    rw [actualPlaneProductEmbed_concat,actualPlaneProductInput_shift T r g x p.1 v p.2 hx hu]
  exact hEq.le.trans (lintegral_mono_set hSub)

theorem actual_planeProduct_line_lintegral {b:ℕ}(v:Ambient b){r:ℝ}(hr:0<r)(g:Ambient b→ℂ)(y:Ambient b):
    ENNReal.ofReal (lineAverage v r g y)≤
      (ENNReal.ofReal (2*r))⁻¹*(∫⁻t in Ioo (-r) r,ENNReal.ofReal ‖g (y-t•v)‖):=by
  unfold lineAverage
  rw [intervalIntegral.integral_of_le (by linarith),
    ←integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity)]
  apply mul_le_mul' le_rfl
  by_cases hI:Integrable (fun t:ℝ=>‖g (y-t•v)‖) (volume.restrict (Ioo (-r) r))
  · exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _=>norm_nonneg _)).le
  · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le

theorem actual_plane_product_point_lower {a b:ℕ}{v:Ambient b}(hv:‖v‖=1)
    {P:PlaneMatrix (a+b)}
    (hR:planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})
    (T:ℝ){r:ℝ}(hr:0<r){g:Ambient b→ℂ}(hg:Measurable g)(x:Ambient (a+b))
    (hx:‖(actualAmbientProduct a b x).1‖<T-r)
    (hIntegrable:IntegrableOn (fun s:Ambient (a+1)=>‖actualPlaneProductInput T g
        (x-actualPlaneProductEmbed v s)‖) (ball (0:Ambient (a+1)) (2*r))):
    actualPlaneLowerFactor a*ENNReal.ofReal (lineAverage v r g (actualAmbientProduct a b x).2)≤
      ENNReal.ofReal (planeAverage (a+1) P (2*r) (actualPlaneProductInput T g) x):=by
  let f:=actualPlaneProductInput (a:=a) T g
  rw [actual_plane_product_average_eq hv hR _ f (actualPlaneProductInput_measurable T hg) x,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ofReal_integral_eq_lintegral_ofReal hIntegrable (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
  apply (mul_le_mul' le_rfl (actual_planeProduct_line_lintegral v hr g _)).trans
  let I:=∫⁻t in Ioo (-r) r,ENNReal.ofReal ‖g ((actualAmbientProduct a b x).2-t•v)‖
  have H:=actual_plane_product_rectangle hv T hr hg x hx
  apply le_trans ?_ (mul_le_mul' le_rfl H)
  rw [actual_planeProduct_ball_scale hr]
  unfold actualPlaneLowerFactor
  have hR0:ENNReal.ofReal r≠0:=(ENNReal.ofReal_pos.mpr hr).ne'
  have hRtop:ENNReal.ofReal r≠⊤:=ENNReal.ofReal_ne_top
  have h2:ENNReal.ofReal (2*r)=(2:ℝ≥0∞)*ENNReal.ofReal r:=by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  change HL.unitVolume a/(2:ℝ≥0∞)^a*((ENNReal.ofReal (2*r))⁻¹*I)≤
    ((ENNReal.ofReal (2*r))^(a+1))⁻¹*(HL.unitVolume a*(ENNReal.ofReal r)^a*I)
  rw [h2,mul_pow,pow_succ (2:ℝ≥0∞),pow_succ (ENNReal.ofReal r),div_eq_mul_inv]
  have hTwo:(2:ℝ≥0∞)≠0:=by norm_num
  have hTwoTop:(2:ℝ≥0∞)≠⊤:=by norm_num
  have hm1:((2:ℝ≥0∞)*ENNReal.ofReal r)⁻¹=(2:ℝ≥0∞)⁻¹*(ENNReal.ofReal r)⁻¹:=
    ENNReal.mul_inv (Or.inl hTwo) (Or.inl hTwoTop)
  have hm2:(((2:ℝ≥0∞)^a)*2*((ENNReal.ofReal r)^a*ENNReal.ofReal r))⁻¹=
    ((2:ℝ≥0∞)^a*2)⁻¹*((ENNReal.ofReal r)^a*ENNReal.ofReal r)⁻¹:=
    ENNReal.mul_inv (Or.inl (mul_ne_zero (pow_ne_zero _ hTwo) hTwo))
      (Or.inl (ENNReal.mul_ne_top (ENNReal.pow_ne_top hTwoTop) hTwoTop))
  have hm3:((2:ℝ≥0∞)^a*2)⁻¹=((2:ℝ≥0∞)^a)⁻¹*(2:ℝ≥0∞)⁻¹:=
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ hTwo)) (Or.inl (ENNReal.pow_ne_top hTwoTop))
  have hm4:((ENNReal.ofReal r)^a*ENNReal.ofReal r)⁻¹=((ENNReal.ofReal r)^a)⁻¹*(ENNReal.ofReal r)⁻¹:=
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ hR0)) (Or.inl (ENNReal.pow_ne_top hRtop))
  rw [hm1,hm2,hm3,hm4]
  have hCancel:(ENNReal.ofReal r)^a*((ENNReal.ofReal r)^a)⁻¹=1:=
    ENNReal.mul_inv_cancel (pow_ne_zero _ hR0) (ENNReal.pow_ne_top hRtop)
  apply le_of_eq
  calc
    _=HL.unitVolume a*((2:ℝ≥0∞)^a)⁻¹*(2:ℝ≥0∞)⁻¹*(ENNReal.ofReal r)⁻¹*I:=by ac_rfl
    _=HL.unitVolume a*((2:ℝ≥0∞)^a)⁻¹*(2:ℝ≥0∞)⁻¹*(ENNReal.ofReal r)⁻¹*I*
      ((ENNReal.ofReal r)^a*((ENNReal.ofReal r)^a)⁻¹):=by rw [hCancel,mul_one]
    _=_:=by ac_rfl

end
end R604
