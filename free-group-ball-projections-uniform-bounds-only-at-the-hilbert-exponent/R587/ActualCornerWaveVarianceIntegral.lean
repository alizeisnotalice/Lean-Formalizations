module
public import R587.ActualCornerWaveVariancePoint
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory Complex
open scoped ENNReal

theorem actual_cornerWaveVariance_small {σ h:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (t tj:ℝ)(hs:2*h≤|t-tj|)(hs2:|t-tj|≤4*h):
    cornerWaveVariance σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t≤3000000000*h^4:=by
  let δ:=h^2
  let V:=fun θ:ℝ=>cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)
  let A:=fun θ:ℝ=>‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖
  let B:=fun θ:ℝ=>‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1/16:=by unfold δ;nlinarith
  have hσ1:σ<1:=by linarith
  letI:=cornerAngleMeasure_probability hσ hσ1
  have hV:Continuous V:=cornerWaveVScalar_continuous_cos hσ hσ1.le hδ (by linarith) _ _ _
  have hA:Continuous A:=(cornerUsefulPlus_continuous hδ (by linarith) (t-tj)).norm.comp (continuous_id.sub continuous_const)
  have hB:Continuous B:=(cornerUsefulMinus_continuous hδ (by linarith) (t-tj)).norm.comp (continuous_id.sub continuous_const)
  have hI:Integrable (fun θ=>(‖V θ‖^2-1)^2) (cornerAngleMeasure σ):=cornerAngleMeasure_integrable_continuous hσ hσ1 (((hV.norm.pow 2).sub continuous_const).pow 2)
  have hJ:Integrable (fun θ=>A θ^2+B θ^2) (cornerAngleMeasure σ):=cornerAngleMeasure_integrable_continuous hσ hσ1 ((hA.pow 2).add (hB.pow 2))
  have hC:∀ᵐ θ∂cornerAngleMeasure σ,(‖V θ‖^2-1)^2≤2000000000*h^4+3000000*δ*(A θ^2+B θ^2):=by
    filter_upwards [cornerAngleMeasure_ae_Ioo (σ:=σ)] with θ hθ
    exact cornerWaveV_small_point hσ hσh hh hh1 t tj θ hs hs2 hθ
  have hInt:=integral_mono_ae hI ((integrable_const (2000000000*h^4)).add (hJ.const_mul (3000000*δ))) hC
  change (∫θ,(‖V θ‖^2-1)^2 ∂cornerAngleMeasure σ)≤∫θ,2000000000*h^4+3000000*δ*(A θ^2+B θ^2) ∂cornerAngleMeasure σ at hInt
  rw [integral_add (integrable_const _) (hJ.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul] at hInt
  rw [integral_const_mul (3000000*δ)] at hInt
  have hmass:=cornerUseful_sum_mass hσ (by linarith) hδ (by linarith) (t-tj)
  change (∫θ,A θ^2+B θ^2 ∂cornerAngleMeasure σ)≤16*Real.pi*δ at hmass
  have hh4:h^4=δ^2:=by unfold δ;ring
  have hmass':(∫θ,A θ^2+B θ^2 ∂cornerAngleMeasure σ)≤64*δ:=hmass.trans (by nlinarith [Real.pi_lt_four,mul_nonneg hδ.le (sub_nonneg.mpr Real.pi_lt_four.le)])
  have H':=mul_le_mul_of_nonneg_left hmass' (by positivity:0≤3000000*δ)
  change (∫θ,(‖V θ‖^2-1)^2 ∂cornerAngleMeasure σ)≤_
  rw [hh4] at hInt ⊢
  nlinarith [sq_nonneg δ]

theorem actual_cornerWaveVariance_large {σ h κ:ℝ}(hσ:0≤σ)(hσh:σ≤h^2)(hh:0<h)(hh1:h≤1/1000)
    (hκ:0<κ)(hκ1:κ≤1/64)(t tj:ℝ)(hs:|t-tj|≤κ*h^2):
    κ*h^2/32≤cornerWaveVariance σ (h^2) (tj+Real.pi/2) (tj-Real.pi/2) t:=by
  let δ:=h^2
  let a:=Real.pi/2
  let b:=a+κ*δ
  let f:=fun θ:ℝ=>(‖cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖^2-1)^2
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1/16:=by unfold δ;nlinarith
  have hσ1:σ<1:=by linarith
  have ha:0<a:=by unfold a;positivity
  have hab:a<b:=by unfold b;linarith [mul_pos hκ hδ]
  have hLength:κ*δ≤Real.pi/4:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hκ1),Real.pi_gt_three]
  have hb:b<Real.pi:=by unfold b a;linarith [Real.pi_pos]
  have hf:Continuous f:=((cornerWaveVScalar_continuous_cos hσ hσ1.le hδ (by linarith) _ _ _).norm.pow 2 |>.sub continuous_const).pow 2
  have hF:Continuous (fun θ=>cornerDensity σ θ*f θ):=(cornerDensity_cont hσ hσ1).mul hf
  change κ*δ/32≤∫θ,f θ ∂cornerAngleMeasure σ
  rw [cornerAngleMeasure_integral hσ hσ1,intervalIntegral.integral_of_le Real.pi_pos.le]
  have hsmall:∀θ∈Ioc a b,(1/32:ℝ)≤cornerDensity σ θ*f θ:=by
    intro θ hθ
    have hΘ:θ∈Ioo 0 Real.pi:=⟨ha.trans hθ.1,hθ.2.trans_lt hb⟩
    have hη:|θ-Real.pi/2|≤κ*δ:=by
      change |θ-a|≤κ*δ
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.1.le)]
      exact (sub_le_iff_le_add).mpr (by simpa [b,add_comm] using hθ.2)
    have hP:1≤f θ:=cornerWaveV_near_point hσ hσh hh hh1 hκ hκ1 t tj θ hs hη hΘ
    have hSin:1/2≤Real.sin θ:=by
      have hC:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ-a)) (by linarith [Real.pi_pos]:Real.pi/4≤Real.pi) (hη.trans hLength)
      rw [Real.cos_abs,Real.cos_pi_div_four] at hC
      have hS:1≤Real.sqrt 2:=by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
      have he:Real.sin θ=Real.cos (θ-a):=(Real.cos_sub_pi_div_two θ).symm
      rw [he]
      linarith
    exact (by
      have H:=mul_le_mul (cornerDensity_central_lower hσ (by linarith) hSin) hP (by norm_num:0≤(1:ℝ)) (cornerDensity_nonneg hσ hσ1 θ)
      simpa using H)
  have hJ:IntegrableOn (fun θ=>cornerDensity σ θ*f θ) (Ioc (0:ℝ) Real.pi):=(hF.intervalIntegrable 0 Real.pi).1
  have hSubset:Ioc a b⊆Ioc (0:ℝ) Real.pi:=Ioc_subset_Ioc ha.le hb.le
  have H:=setIntegral_mono_on (integrable_const (1/32:ℝ)) (hJ.mono_set hSubset) measurableSet_Ioc hsmall
  have H':(∫θ in Ioc a b,cornerDensity σ θ*f θ)≤∫θ in Ioc (0:ℝ) Real.pi,cornerDensity σ θ*f θ:=
    setIntegral_mono_set hJ (ae_of_all _ (fun θ=>mul_nonneg (cornerDensity_nonneg hσ hσ1 θ) (sq_nonneg _))) (ae_of_all _ hSubset)
  have H'' := H.trans H'
  rw [setIntegral_const] at H''
  change (volume (Ioc a b)).toReal*(1/32)≤_ at H''
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at H''
  change (b-a)*(1/32)≤_ at H''
  unfold b at H''
  linarith

end R587
