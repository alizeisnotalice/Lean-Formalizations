module
public import R604.ActualPlaneProductNormLower
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000

theorem actual_plane_product_norm_measurable {a n:ℕ}(V:Finset (Ambient (n+1)))
    (P:Ambient (n+1)→PlaneMatrix (a+(n+1)))
    (hV:∀v∈V,‖v‖=1)(hP:∀v∈V,IsPlaneProjection (a+1) (P v))
    (hRange:∀v∈V,planeRange (P v)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})
    (g:Ambient (n+1)→ℂ)(hg:Measurable g)(hG0:0<∫⁻y,ENNReal.ofReal (‖g y‖^2))
    (hGf:(∫⁻y,ENNReal.ofReal (‖g y‖^2))≠⊤):
    actualPlaneLowerNormFactor a*(eLpNorm (lineMaximal V g) 2 volume/eLpNorm g 2 volume)≤
      strongOperatorNorm 2 (planeMaximal (a+1) (V.image P)):=by
  have hW:∀m:ℕ,Measurable (fun y=>(actualLineRatBound V m g y)^2):=
    fun m=>(actualLineRatBound_measurable V m hg).pow_const 2
  have hMo:Monotone (fun m:ℕ=>fun y=>(actualLineRatBound V m g y)^2):=by
    intro m l hml y;exact pow_le_pow_left' (actualLineRatBound_mono V g y hml) _
  have hEq:(∫⁻y,(lineMaximal V g y)^2)=⨆m:ℕ,∫⁻y,(actualLineRatBound V m g y)^2:=by
    rw [←lintegral_iSup hW hMo]
    apply lintegral_congr_ae
    filter_upwards [actual_line_finite_rat_limit V hV g hg hGf] with y hy
    rw [hy,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  have hBound:(actualPlaneLowerNormFactor a)^2*
      ((∫⁻y,(lineMaximal V g y)^2)/(∫⁻y,ENNReal.ofReal (‖g y‖^2)))≤
      (strongOperatorNorm 2 (planeMaximal (a+1) (V.image P)))^2:=by
    rw [hEq,ENNReal.iSup_div,ENNReal.mul_iSup]
    exact iSup_le (fun m=>actual_plane_product_norm_cutoff V P hV hP hRange m g hg hG0 hGf)
  have hM: AEMeasurable (lineMaximal V g) volume:=
    (line_finite_strong_two n V g hg.aestronglyMeasurable hGf).1
  rw [←eLpNorm_ennreal_two_sq hM,←eLpNorm_complex_two_sq hg.aestronglyMeasurable] at hBound
  have H:(actualPlaneLowerNormFactor a*(eLpNorm (lineMaximal V g) 2 volume/eLpNorm g 2 volume))^2≤
      (strongOperatorNorm 2 (planeMaximal (a+1) (V.image P)))^2:=by
    rw [mul_pow,←ENNReal.rpow_natCast (x:=eLpNorm _ _ _ / _),ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    simp only [ENNReal.rpow_natCast]
    exact hBound
  have H':=ENNReal.rpow_le_rpow H (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at H'
  norm_num at H'
  exact H'

theorem actual_plane_product_norm_transfer {a n:ℕ}(V:Finset (Ambient (n+1)))
    (P:Ambient (n+1)→PlaneMatrix (a+(n+1)))
    (hV:∀v∈V,‖v‖=1)(hP:∀v∈V,IsPlaneProjection (a+1) (P v))
    (hRange:∀v∈V,planeRange (P v)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)}):
    actualPlaneLowerNormFactor a*strongOperatorNorm 2 (lineMaximal V)≤
      strongOperatorNorm 2 (planeMaximal (a+1) (V.image P)):=by
  unfold strongOperatorNorm
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun h0=>?_
  let g:=hf.aestronglyMeasurable.mk f
  have hg:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hLf:MemLp g 2 volume:=hf.ae_eq hfg
  have hEq:eLpNorm f 2 volume=eLpNorm g 2 volume:=eLpNorm_congr_ae hfg
  have hI:=eLpNorm_complex_two_sq (μ:=volume) hg.aestronglyMeasurable
  have hG0:0<∫⁻y,ENNReal.ofReal (‖g y‖^2):=by rw [←hI,←hEq];exact pos_iff_ne_zero.mpr (pow_ne_zero _ h0)
  have hGf:=memLp_two_power_finite hLf
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀v∈V,lineMaximal {v} f x=lineMaximal {v} g x:=
    (ae_ball_iff V.finite_toSet.countable).mpr (fun v hv=>line_unit_maximal_ae_eq n (hV v hv) hfg)
  have hMax:lineMaximal V f=ᵐ[volume]lineMaximal V g:=by
    filter_upwards [hAll] with x hx
    rw [lineMaximal_eq_biSup V f x,lineMaximal_eq_biSup V g x]
    exact iSup_congr (fun v=>iSup_congr (hx v))
  rw [hEq,eLpNorm_congr_ae hMax]
  exact actual_plane_product_norm_measurable V P hV hP hRange g hg hG0 hGf
end
end R604
