module
public import R604.ActualPlaneBoundedPoint
public import R604.ActualFixedRadiusSmalltest
public import R604.ActualLowerArbitraryN
public import R604.ActualPlaneFiniteBounds
@[expose] public section
namespace R604
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_plane_grid_rates (a c k m:ℕ)(hm:0<m)(h:k≤(a+1)*c){p:ℝ}(hp:0<p):
    let j:=min k c
    let n:=a+(1+c)
    actualPlaneLowerFactor a*ENNReal.ofReal (lowerDimensionConstant n j p*(m:ℝ)^(((j:ℝ)+1)/p-1))≤
      worstSubsetNorm (actualPlaneSharpCarrier a c k h) (m^j) (planeMaximal (a+1)) (ENNReal.ofReal p) ∧
    actualPlaneLowerFactor a*ENNReal.ofReal (lowerDimensionConstant n j 1*(m:ℝ)^j)≤
      worstSubsetWeakOne (actualPlaneSharpCarrier a c k h) (m^j) (planeMaximal (a+1)):=by
  intro j n
  let δ:ℝ:=1/(10*(m:ℝ))
  have hδ:0<δ:=by positivity
  obtain ⟨V,g,S,J,A,hV,hJ,hJm,hCount,hA,hAf,hg,hS,hVol,hMass,hPos,hG,hOut⟩:=
    actual_projective_fixed_radius_smalltest (k:=j) hm (actualLowerSlopeLineCarrier c k)
      (actualPlaneSharpCarrier_line_input c k) (actualLowerSlopeLineCarrier_interior c k)
  obtain ⟨E,f,U,L,hL,hE,hCard,hf,hU,hVolume,hFM,hOutF⟩:=
    actual_plane_bounded_witness_transfer h V hV g hg hG S hS (δ/3) (by positivity) hOut
  let B:=volume (ball (0:Ambient a) L)*A
  let C:ℝ≥0∞:=(2:ℝ≥0∞)^n*B*ENNReal.ofReal (6*δ)^(j+1)
  have hB:0<B:=ENNReal.mul_pos (measure_ball_pos _ _ hL).ne' hA.ne'
  have hBf:B≠⊤:=ENNReal.mul_ne_top measure_ball_lt_top.ne hAf
  have hCf:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hBf) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hCountN:m^j≤n*J:=hCount.trans (Nat.mul_le_mul_right _ (by dsimp[n];omega))
  have hMassF(q:ℝ)(hq:0<q):(∫⁻x,ENNReal.ofReal (‖f x‖^q))≤C:=by
    rw [hFM q hq]
    apply (mul_le_mul' le_rfl (hMass q hq)).trans_eq
    dsimp [C,B,n,δ];simp only [pow_add];ac_rfl
  have hLp(q:ℝ)(hq:0<q):MemLp f (ENNReal.ofReal q) volume:=
    memLp_of_finite_power hf hq (ne_top_of_le_ne_top hCf (hMassF q hq))
  have hN(q:ℝ)(hq:0<q):eLpNorm f (ENNReal.ofReal q) volume≠0:=by
    rw [eLpNorm_ofReal_power hf.aestronglyMeasurable hq,hFM q hq]
    exact (ENNReal.rpow_pos (ENNReal.mul_pos (mul_ne_zero (pow_ne_zero _ (show (2:ℝ≥0∞)≠0 by norm_num)) (measure_ball_pos (volume:Measure (Ambient a)) 0 hL).ne') (hPos q hq).ne')
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) measure_ball_lt_top.ne) (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hAf) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (hMass q hq)))).ne'
  have hUpper(q:ℝ)(hq:0<q):eLpNorm f (ENNReal.ofReal q) volume≤C^(1/q:ℝ):=by
    rw [eLpNorm_ofReal_power hf.aestronglyMeasurable hq]
    exact ENNReal.rpow_le_rpow (hMassF q hq) (by positivity)
  have hM:=plane_finite_strong_two (by omega:0<a+1) E (fun P hP=>(hE P hP).2) f hf.aestronglyMeasurable
    (by simpa only [Real.rpow_two] using ne_top_of_le_ne_top hCf (hMassF 2 (by norm_num)))
  have hVU:volume U=B*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^j:=by rw [hVolume,hVol];dsimp[B,δ];ac_rfl
  have hLw:1/(60*Real.pi*(m:ℝ))≤δ/6:=by
    dsimp [δ];rw [show (1/(10*(m:ℝ)))/6=1/(60*(m:ℝ)) by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have hmR:0<(m:ℝ):=by exact_mod_cast hm
    nlinarith [Real.pi_gt_three,mul_pos (sub_pos.mpr Real.pi_gt_three) hmR]
  have hB0:=actualPlaneLowerFactor_pos a
  have hBF:=actualPlaneLowerFactor_finite a
  let t:ℝ:=(actualPlaneLowerFactor a).toReal*(δ/6)
  have ht:0<t:=mul_pos (ENNReal.toReal_pos hB0.ne' hBF) (by positivity)
  have htEq:ENNReal.ofReal t=actualPlaneLowerFactor a*ENNReal.ofReal (δ/6):=by dsimp[t];rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hBF]
  have hSub:U⊆{x|ENNReal.ofReal t<planeMaximal (a+1) E f x}:=by
    intro x hx
    apply lt_of_lt_of_le ?_ (hOutF x hx)
    rw [htEq]
    apply ENNReal.mul_lt_mul_right hB0.ne' hBF
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity:0<δ/3)).mpr (by linarith)
  refine ⟨?_,?_⟩
  · have H:=eLpNorm_ENNReal_lower hM.1 hU hp hOutF
    rw [hVU] at H
    have T:=mul_le_mul' (le_refl (actualPlaneLowerFactor a)) (lowerRate_formula (by dsimp[n];omega:0<n) hm hCountN hp hB hBf (hLw.trans (by linarith:δ/6≤δ/3)))
    apply T.trans
    rw [←mul_div_assoc,←mul_assoc]
    apply (ENNReal.div_le_div H (hUpper p hp)).trans
    unfold worstSubsetNorm
    refine le_iSup_of_le E (le_iSup_of_le (fun P hP=>(hE P hP).1) (le_iSup_of_le (hCard.trans (hJ.trans_le hJm)) ?_))
    unfold strongOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le (hLp p hp) (le_iSup_of_le (hN p hp) le_rfl))
  · have hUpper1:eLpNorm f 1 volume≤C:=by simpa using hUpper 1 zero_lt_one
    have H:ENNReal.ofReal t*volume U≤weakOneSeminorm (planeMaximal (a+1) E f):=
      (mul_le_mul' le_rfl (measure_mono hSub)).trans (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    rw [htEq,hVU] at H
    have T:=mul_le_mul' (le_refl (actualPlaneLowerFactor a)) (lowerRate_weak_formula (by dsimp[n];omega:0<n) hm hCountN hB hBf hLw)
    apply T.trans
    rw [←mul_div_assoc,←mul_assoc]
    apply (ENNReal.div_le_div H hUpper1).trans
    unfold worstSubsetWeakOne
    refine le_iSup_of_le E (le_iSup_of_le (fun P hP=>(hE P hP).1) (le_iSup_of_le (hCard.trans (hJ.trans_le hJm)) ?_))
    unfold weakOneOperatorNorm
    exact le_iSup_of_le f (le_iSup_of_le (by simpa using hLp 1 zero_lt_one) (le_iSup_of_le (by simpa using hN 1 zero_lt_one) le_rfl))
end
end R604
