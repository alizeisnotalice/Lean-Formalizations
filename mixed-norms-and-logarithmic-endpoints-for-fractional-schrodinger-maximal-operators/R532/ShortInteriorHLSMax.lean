module
public import R532.ShortInteriorWeightBounds
public import R17.ActualStrongMax

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLineIso:ℝ≃ₗᵢ[ℝ] R136.X 1 where
  toLinearEquiv:={
    toFun:=fun x=>WithLp.toLp 2 (fun _:Fin 1=>x)
    invFun:=fun z=>z 0
    left_inv:=fun x=>rfl
    right_inv:=fun z=>by ext i;fin_cases i;rfl
    map_add':=fun x y=>by ext i;rfl
    map_smul':=fun c x=>by ext i;rfl }
  norm_map':=fun x=>by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs];rfl

def shortInteriorCenteredMax (g:ℝ→ℝ)(x:ℝ):ℝ:=
  R17.maxReal 0 (fun z:R136.X 1=>g (shortInteriorLineIso.symm z)) (shortInteriorLineIso x)

theorem shortInteriorCenteredMax_measurable (g:ℝ→ℝ):Measurable (shortInteriorCenteredMax g):=
  ((R136.posMax_measurable (by norm_num:0≤(0:ℝ)) (fun z:R136.X 1=>ENNReal.ofReal (g (shortInteriorLineIso.symm z)))).ennreal_toReal).comp shortInteriorLineIso.continuous.measurable

theorem shortInteriorCenteredMax_strong {g:ℝ→ℝ}(hg:Measurable g)(hI:Integrable g)(hn:∀x,0≤g x)
    {p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (shortInteriorCenteredMax g x^p))≤ENNReal.ofReal (6*p*2^(p-1)/(p-1))*(∫⁻x,ENNReal.ofReal (g x^p)):=by
  let e:=shortInteriorLineIso
  let G:=fun z:R136.X 1=>g (e.symm z)
  have hE:=e.measurePreserving
  have hS:=e.symm.measurePreserving
  have hG:Measurable G:=hg.comp e.symm.continuous.measurable
  have hGI:Integrable G:=hS.integrable_comp_of_integrable hI
  have H:=R17.actual_maximal_strong_rpow hG hGI (fun z=>hn _) (α:=0) (by norm_num) hp
  simp only [add_zero,zero_add,one_pow,pow_one,one_mul] at H
  have h1:(∫⁻x,ENNReal.ofReal (shortInteriorCenteredMax g x^p))=(∫⁻z,ENNReal.ofReal ((R17.maxReal 0 G z)^p)):=by
    exact hE.lintegral_comp ((R136.posMax_measurable (by norm_num:0≤(0:ℝ)) _).ennreal_toReal.pow_const _ |> ENNReal.measurable_ofReal.comp)
  have h2:(∫⁻z,ENNReal.ofReal (G z^p))=(∫⁻x,ENNReal.ofReal (g x^p)):=hS.lintegral_comp (ENNReal.measurable_ofReal.comp (hg.pow_const _))
  rw [h1,←h2]
  convert H using 2 <;> ring

theorem shortInteriorCenteredMax_avg {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hBound:∀x,g x≤B)(x:ℝ){r:ℝ}(hr:0<r):
    (∫⁻y in ball x r,ENNReal.ofReal (g y))≤ENNReal.ofReal (2*r*shortInteriorCenteredMax g x):=by
  let e:=shortInteriorLineIso
  let G:=fun z:R136.X 1=>ENNReal.ofReal (g (e.symm z))
  have hG:Measurable G:=ENNReal.measurable_ofReal.comp (hg.comp e.symm.continuous.measurable)
  have hM:R136.posMax 0 G (e x)≤ENNReal.ofReal B:=by
    unfold R136.posMax R136.posApertureAvg
    apply iSup_le;intro s;apply iSup_le;intro y
    split
    · rename_i hc
      exact (R136.posBallAvg_mono y s (fun z=>ENNReal.ofReal_le_ofReal (hBound _))).trans_eq (R17.posBallAvg_const _ y hc.1)
    · exact zero_le
  have hTop:R136.posMax 0 G (e x)≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hAvg:=R136.posAvg_le_max (g:=G) (x:=e x) (y:=e x) hr (α:=0) (by simp)
  have hJ:=mul_le_mul_left hAvg (volume (ball (e x) r))
  rw [R136.posAvg_mul_vol G _ hr] at hJ
  have hBall:e ⁻¹' ball (e x) r=ball x r:=by ext y;simp [e,e.isometry.dist_eq]
  have hInt:(∫⁻y in ball x r,ENNReal.ofReal (g y))=∫⁻z in ball (e x) r,G z:=by
    rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball,←e.measurePreserving.lintegral_comp (hG.indicator measurableSet_ball)]
    apply lintegral_congr;intro y
    change (ball x r).indicator (fun y=>ENNReal.ofReal (g y)) y=(ball (e x) r).indicator G (e y)
    by_cases h:y∈ball x r
    · have h':e y∈ball (e x) r:=by rw [←hBall] at h;exact h
      rw [indicator_of_mem h,indicator_of_mem h'];simp [G]
    · have h':e y∉ball (e x) r:=by rw [←hBall] at h;exact h
      simp [h,h']
  have hVol:volume (ball (e x) r)=volume (ball x r):=by rw [←e.measurePreserving.map_eq,Measure.map_apply e.continuous.measurable measurableSet_ball,hBall]
  rw [←hInt,hVol,Real.volume_ball,←ENNReal.ofReal_toReal hTop,←ENNReal.ofReal_mul (by positivity)] at hJ
  exact hJ.trans_eq (by congr 1;unfold shortInteriorCenteredMax R17.maxReal;ring)

end
end R532
