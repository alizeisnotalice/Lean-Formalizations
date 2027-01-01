module
public import R604.ActualCurveLift

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal
noncomputable section

theorem actual_projective_curve_test {n m:ℕ} (hm:1<(m:ℝ)) (hlog:100≤Real.log (m:ℝ))
    (Z:Set (Ambient n)) (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z 1):
    ∃ (V:Finset (Ambient n)) (f:Ambient n→ℂ) (A:ℝ≥0∞),
      (V:Set (Ambient n))⊆Z ∧ V.card≤m ∧ m≤n*V.card ∧
      0<A ∧ A≠⊤ ∧ Measurable f ∧
      0<(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) ∧
      (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤
        (2:ℝ≥0∞)^n*A*ENNReal.ofReal (4*Real.log (m:ℝ)) ∧
      A*ENNReal.ofReal ((V.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ)))≤
        (∫⁻x,(lineMaximal V f x)^2 ∂volume) ∧
      A*ENNReal.ofReal ((V.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ)))≤
        (∫⁻x,(lineHilbertMaximal V f x)^2 ∂volume):=by
  classical
  have hm0:0<m:=by exact_mod_cast (zero_lt_one.trans hm)
  obtain ⟨G,v,L,hCount,hL,hV,hInj⟩:=actual_projective_grid hm0 Z hRep hDim
  obtain ⟨e,c,hc,hcf,he,hMap⟩:=actual_linear_split L hL
  let R:ℝ:=1+∑q∈G,‖(e (v q)).1‖
  have hR:0<R:=by unfold R;positivity
  have hV' (q:Fin 1→Fin m) (hq:q∈G):‖(e (v q)).1‖≤R:=by
    have H:=Finset.single_le_sum (f:=fun q=>‖(e (v q)).1‖) (fun _ _=>norm_nonneg _) hq
    unfold R
    linarith
  let A:=c*(addHaar:Measure (LinearMap.ker L)) (ball 0 R)
  have hA:0<A:=pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' (measure_ball_pos _ _ hR).ne')
  have hAf:A≠⊤:=ENNReal.mul_ne_top hcf measure_ball_lt_top.ne
  let E0:Set (Ambient 2):=⋃q∈G,curveStrip (curveInner m) (1/4) (1/(10*(m:ℝ))) (gridSlope q 0)
  have hE0:MeasurableSet E0:=MeasurableSet.biUnion G.finite_toSet.countable (fun q _=>curveStrip_measurable _ _ _ _)
  let E:Set (Ambient n):=e ⁻¹' (ball 0 R×ˢE0)
  let f:=liftedCurveInput e R m
  let V:=G.image v
  have hVE:(V:Set (Ambient n))⊆Z:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    exact (hV q hq).1
  have hJ:V.card=G.card:=Finset.card_image_of_injective G hInj
  have hF:=liftedCurveInput_mass e he hMap R hm
  have hF':0<(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
    unfold f
    rw [hF]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc.ne' (measure_ball_pos _ _ (by positivity:0<2*R)).ne')
      (ENNReal.ofReal_pos.mpr (by linarith:0<4*Real.log (m:ℝ))).ne')
  have hUpper:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤
      (2:ℝ≥0∞)^n*A*ENNReal.ofReal (4*Real.log (m:ℝ)):=by
    unfold f
    rw [hF]
    apply (mul_le_mul' (mul_le_mul' le_rfl (ker_ball_volume_growth L hR)) le_rfl).trans_eq
    unfold A
    ac_rfl
  have hE:MeasurableSet E:=(measurableSet_ball.prod hE0).preimage e.toContinuousLinearEquiv.continuous.measurable
  have hOut:∀x∈E,ENNReal.ofReal (curveLogWeight m (L x 0))≤lineMaximal V f x ∧
      ENNReal.ofReal (curveLogWeight m (L x 0))≤lineHilbertMaximal V f x :=by
    intro x hx
    have hxK:‖(e x).1‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx.1
    have hxE:L x∈E0:=by rw [←he];exact hx.2
    obtain ⟨q,hq,hQ⟩:=mem_iUnion₂.mp hxE
    have hX:0<L x 0:=(curveInner_bounds hm hlog).1.trans hQ.1
    have hX':L x 0<1:=by linarith [hQ.2.1]
    have H:=liftedCurveInput_operators e he hR hm q x (v q) hX hX' (hV q hq).2 hxK (hV' q hq)
    have hTest:=curveLog_point hm hlog q hQ
    have hv:v q∈V:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
    constructor
    · unfold lineMaximal
      apply (ENNReal.ofReal_le_ofReal hTest.1).trans
      rw [←H.1]
      exact le_iSup_of_le (v q) (le_iSup_of_le hv (le_iSup_of_le (L x 0) (le_iSup_of_le hX le_rfl)))
    · unfold lineHilbertMaximal
      apply (ENNReal.ofReal_le_ofReal hTest.2).trans
      rw [←H.2]
      exact le_iSup_of_le (v q) (le_iSup_of_le hv (le_iSup_of_le (L x 0/4) (le_iSup_of_le (by positivity:0<L x 0/4) le_rfl)))
  have hMass:A*ENNReal.ofReal ((G.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ)))≤
       ∫⁻x in E,ENNReal.ofReal ((curveLogWeight m (L x 0))^2) ∂volume :=by
    unfold E
    rw [split_lintegral_weight e he hMap measurableSet_ball hE0 (w:=fun y=>ENNReal.ofReal ((curveLogWeight m (y 0))^2)) (by unfold curveLogWeight;fun_prop)]
    exact mul_le_mul' le_rfl (curveLog_strip_mass hm hlog G)
  have hCompare (J:Ambient n→ℝ≥0∞) (hJ:∀x∈E,ENNReal.ofReal (curveLogWeight m (L x 0))≤J x):
      (∫⁻x in E,ENNReal.ofReal ((curveLogWeight m (L x 0))^2) ∂volume)≤∫⁻x,(J x)^2 ∂volume:=by
    rw [←lintegral_indicator hE]
    apply lintegral_mono
    intro x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
      have hxE:L x∈E0:=by rw [←he];exact hx.2
      obtain ⟨q,hq,hQ⟩:=mem_iUnion₂.mp hxE
      have hPos:0<L x 0:=(curveInner_bounds hm hlog).1.trans hQ.1
      rw [ENNReal.ofReal_pow (by unfold curveLogWeight; positivity)]
      exact pow_le_pow_left' (hJ x hx) 2
    · rw [indicator_of_notMem hx];exact zero_le
  refine ⟨V,f,A,hVE,hJ.trans_le (Finset.card_le_univ G |>.trans_eq (by simp)),?_,hA,hAf,
    liftedCurveInput_measurable e R m,hF',hUpper,?_,?_⟩
  · rw [hJ];simpa using hCount
  · rw [hJ]
    exact hMass.trans (hCompare _ (fun x hx=>(hOut x hx).1))
  · rw [hJ]
    exact hMass.trans (hCompare _ (fun x hx=>(hOut x hx).2))

end
end R604
