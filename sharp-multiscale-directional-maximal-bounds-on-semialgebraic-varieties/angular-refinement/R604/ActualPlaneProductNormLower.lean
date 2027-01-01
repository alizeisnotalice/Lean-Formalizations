module
public import R604.ActualLineRationalLower
public import R604.ActualLinearWeightedL2Transfer
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1300000

def actualPlaneLowerNormFactor (a:ℕ):ℝ≥0∞:=
  (actualPlaneLowerFactor a)/((2:ℝ≥0∞)^a)^(1/2:ℝ)

theorem actualPlaneLowerNormFactor_pos (a:ℕ):0<actualPlaneLowerNormFactor a:=
  ENNReal.div_pos (actualPlaneLowerFactor_pos a).ne' (by simp [ENNReal.rpow_eq_top_iff])

theorem actualPlaneLowerNormFactor_finite (a:ℕ):actualPlaneLowerNormFactor a≠⊤:=
  ENNReal.div_ne_top (actualPlaneLowerFactor_finite a)
    (by positivity)

/-- A bounded rational-radius test gives a genuine quantitative lower
bound on the original all-radius plane maximal. The factor is independent
of the radius cutoff; the transverse box can be arbitrarily large. -/
theorem actual_plane_product_norm_cutoff {a n:ℕ}(V:Finset (Ambient (n+1)))
    (P:Ambient (n+1)→PlaneMatrix (a+(n+1)))
    (hV:∀v∈V,‖v‖=1)(hP:∀v∈V,IsPlaneProjection (a+1) (P v))
    (hRange:∀v∈V,planeRange (P v)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})
    (m:ℕ)(g:Ambient (n+1)→ℂ)(hg:Measurable g)
    (hG0:0<∫⁻y,ENNReal.ofReal (‖g y‖^2))
    (hGf:(∫⁻y,ENNReal.ofReal (‖g y‖^2))≠⊤):
    (actualPlaneLowerNormFactor a)^2*
      ((∫⁻y,(actualLineRatBound V m g y)^2)/(∫⁻y,ENNReal.ofReal (‖g y‖^2)))≤
      (strongOperatorNorm 2 (planeMaximal (a+1) (V.image P)))^2:=by
  let L:ℝ:=(m:ℝ)+1
  let T:ℝ:=2*L
  let f:=actualPlaneProductInput (a:=a) T g
  let E:=V.image P
  let G:=∫⁻y,ENNReal.ofReal (‖g y‖^2)
  let W:=actualLineRatBound V m g
  let B:=actualPlaneLowerFactor a
  have hL:0<L:=by dsimp [L];positivity
  have hT:0<T:=by dsimp [T];positivity
  have hf:Measurable f:=actualPlaneProductInput_measurable T hg
  have hMass:(∫⁻x,ENNReal.ofReal (‖f x‖^2))=volume (ball (0:Ambient a) T)*G:=
    actualPlaneProductInput_mass T hg
  have hMF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≠⊤:=by rw [hMass];exact ENNReal.mul_ne_top measure_ball_lt_top.ne hGf
  have hMP:0<∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
    rw [hMass];exact ENNReal.mul_pos (measure_ball_pos volume _ hT).ne' hG0.ne'
  have hLp:MemLp f 2 volume:=by simpa using memLp_of_finite_power hf (p:=2) (by norm_num) (by simpa using hMF)
  have hNonzero:eLpNorm f 2 volume≠0:=by
    intro h
    have H:=eLpNorm_complex_two_sq (μ:=volume) hf.aestronglyMeasurable
    rw [h,zero_pow (by norm_num:2≠0)] at H;exact hMP.ne' H.symm
  have hE:∀p∈E,IsPlaneProjection (a+1) p:=by
    intro p hp;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp;exact hP v hv
  have hI:∀ᵐx:Ambient (a+(n+1))∂volume,∀v∈V,∀r:ℝ,0<r→
      IntegrableOn (fun t:Ambient (a+1)=>‖f (x-actualPlaneProductEmbed v t)‖) (ball (0:Ambient (a+1)) (2*r)):=by
    apply (ae_ball_iff V.finite_toSet.countable).mpr
    intro v hv
    filter_upwards [actual_continuous_shift_local_integrable (actualPlaneProductEmbed v)
      (actualPlaneProductEmbed_isometry (a:=a) (hV v hv)).continuous f hf hMF] with x hx
    intro r hr
    exact (hx (fun _=>2*r) (fun _=>by positivity)).mono_set planeBall_subset_radiusBox
  let S: Set (Ambient (a+(n+1))):=(actualAmbientProduct a (n+1)) ⁻¹' (ball (0:Ambient a) L×ˢuniv)
  have hS:MeasurableSet S:=(measurableSet_ball.prod MeasurableSet.univ).preimage (actualAmbientProduct a (n+1)).continuous.measurable
  have hPoint:∀ᵐx:Ambient (a+(n+1))∂volume,
      S.indicator (fun x=>B*W (actualAmbientProduct a (n+1) x).2) x≤planeMaximal (a+1) E f x:=by
    filter_upwards [hI] with x hx
    by_cases hs:x∈S
    · rw [indicator_of_mem hs]
      have hX:‖(actualAmbientProduct a (n+1) x).1‖<L:=by
        simpa [Metric.mem_ball,dist_zero_right] using hs.1
      unfold W actualLineRatBound
      simp only [ENNReal.mul_iSup]
      refine iSup_le fun v=>iSup_le fun q=>iSup_le fun hq=>?_
      have hqr:0<(q:ℝ):=by exact_mod_cast hq.1
      have hX':‖(actualAmbientProduct a (n+1) x).1‖<T-(q:ℝ):=by dsimp [T,L] at *;linarith [hq.2]
      apply (actual_plane_product_point_lower (hV v v.property) (hRange v v.property) T hqr hg x hX'
        (hx v v.property _ hqr)).trans
      unfold planeMaximal
      exact le_iSup_of_le (P v) (le_iSup_of_le (Finset.mem_image.mpr ⟨v,v.property,rfl⟩)
        (le_iSup_of_le (2*(q:ℝ)) (le_iSup_of_le (by positivity:0<2*(q:ℝ)) le_rfl)))
    · rw [indicator_of_notMem hs];exact zero_le
  have hW:Measurable W:=actualLineRatBound_measurable V m hg
  have hMassOut:(∫⁻x,(S.indicator (fun x=>B*W (actualAmbientProduct a (n+1) x).2) x)^2)=
      B^2*volume (ball (0:Ambient a) L)*(∫⁻y,(W y)^2):=by
    let F:Ambient a×Ambient (n+1)→ℝ≥0∞:=fun p=>(ball (0:Ambient a) L×ˢuniv).indicator (fun q=>B^2*(W q.2)^2) p
    have hF:Measurable F:=(measurable_const.mul ((hW.comp measurable_snd).pow_const 2)).indicator
      (measurableSet_ball.prod MeasurableSet.univ)
    have H:∀x:Ambient (a+(n+1)),(S.indicator (fun x=>B*W (actualAmbientProduct a (n+1) x).2) x)^2=
        F (actualAmbientProduct a (n+1) x):=by
      intro x;by_cases hx:x∈S
      · rw [indicator_of_mem hx];unfold F;rw [indicator_of_mem (show (actualAmbientProduct a (n+1) x)∈ball (0:Ambient a) L×ˢuniv from hx),mul_pow]
      · rw [indicator_of_notMem hx,zero_pow (by norm_num:2≠0)];unfold F;rw [indicator_of_notMem (show (actualAmbientProduct a (n+1) x)∉ball (0:Ambient a) L×ˢuniv from hx)]
    simp_rw [H]
    rw [(actualAmbientProduct_measure a (n+1)).lintegral_comp hF]
    change (∫⁻p,F p∂(volume:Measure (Ambient a)).prod volume)=_
    unfold F
    rw [lintegral_indicator (measurableSet_ball.prod MeasurableSet.univ),←Measure.prod_restrict]
    have hProd:Measurable (fun q:Ambient a×Ambient (n+1)=>B^2*(W q.2)^2):=measurable_const.mul ((hW.comp measurable_snd).pow_const 2)
    rw [lintegral_prod _ hProd.aemeasurable]
    simp only [Measure.restrict_univ]
    simp_rw [lintegral_const_mul _ (hW.pow_const 2),lintegral_const,Measure.restrict_apply_univ]
    ac_rfl
  have hUpper:=lintegral_mono_ae (hPoint.mono (fun x hx=>pow_le_pow_left' hx 2))
  rw [hMassOut] at hUpper
  have hM: AEMeasurable (planeMaximal (a+1) E f) volume:=
    (plane_finite_strong_two (by omega) E hE f hf.aestronglyMeasurable hMF).1
  have hNorm:eLpNorm (planeMaximal (a+1) E f) 2 volume/eLpNorm f 2 volume≤
      strongOperatorNorm 2 (planeMaximal (a+1) E):=
    le_iSup_of_le f (le_iSup_of_le hLp (le_iSup_of_le hNonzero le_rfl))
  have hNormSq:=pow_le_pow_left' hNorm 2
  simp only [←ENNReal.rpow_natCast] at hNormSq
  rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)] at hNormSq
  simp only [ENNReal.rpow_natCast] at hNormSq
  rw [eLpNorm_ennreal_two_sq hM,eLpNorm_complex_two_sq hf.aestronglyMeasurable,hMass] at hNormSq
  apply le_trans ?_ ((ENNReal.div_le_div_right hUpper (volume (ball (0:Ambient a) T)*G)).trans hNormSq)
  have hVol:volume (ball (0:Ambient a) T)=(2:ℝ≥0∞)^a*volume (ball (0:Ambient a) L):=by
    have H:=Measure.addHaar_ball_mul_of_pos (volume:Measure (Ambient a)) (0:Ambient a) (by norm_num:0<(2:ℝ)) L
    simpa [T,ambient_finrank] using H
  rw [hVol]
  let V0:=volume (ball (0:Ambient a) L)
  have hV0:V0≠0:=(measure_ball_pos volume _ hL).ne'
  have hVf:V0≠⊤:=measure_ball_lt_top.ne
  have hTwo:(2:ℝ≥0∞)^a≠0:=by positivity
  have hTwoF:(2:ℝ≥0∞)^a≠⊤:=ENNReal.pow_ne_top (by norm_num)
  change (actualPlaneLowerNormFactor a)^2*((∫⁻y,(W y)^2)/G)≤
    (B^2*V0*(∫⁻y,(W y)^2))/((2:ℝ≥0∞)^a*V0*G)
  unfold actualPlaneLowerNormFactor
  change (B/((2:ℝ≥0∞)^a)^(1/2:ℝ))^2*((∫⁻y,(W y)^2)/G)≤_
  rw [←ENNReal.rpow_natCast,ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
    ←ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat,show (1/2:ℝ)*(2:ℝ)=1 by norm_num,ENNReal.rpow_one]
  have hB2:B^(2:ℝ)=B^(2:ℕ):=by exact_mod_cast (ENNReal.rpow_natCast B 2)
  rw [hB2]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero hTwo hV0)) (Or.inl (ENNReal.mul_ne_top hTwoF hVf)),
    ENNReal.mul_inv (Or.inl hTwo) (Or.inl hTwoF)]
  apply le_of_eq
  calc
    _=(B^2*((2:ℝ≥0∞)^a)⁻¹*(∫⁻y,(W y)^2)*G⁻¹)*(V0*V0⁻¹):=by rw [ENNReal.mul_inv_cancel hV0 hVf,mul_one];ac_rfl
    _=_:=by ac_rfl
end
end R604
