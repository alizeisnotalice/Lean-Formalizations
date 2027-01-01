module
public import R604.ActualLowerProjectiveTest
@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section
theorem actual_projective_fixed_radius_smalltest {n k m:ℕ} (hm:0<m) (Z:Set (Ambient n))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k):
    ∃ (V:Finset (Ambient n)) (f:Ambient n→ℂ) (E:Set (Ambient n))
      (J:ℕ) (A:ℝ≥0∞),
      let δ:=1/(10*(m:ℝ))
      (V:Set (Ambient n))⊆Z ∧ V.card=J ∧ J≤m^k ∧ m^k≤n*J ∧
      0<A ∧ A≠⊤ ∧ Measurable f ∧ MeasurableSet E ∧
      volume E = A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k ∧
      (∀p:ℝ,0<p→(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume)≤(2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1)) ∧
      (∀p:ℝ,0<p→0<∫⁻x,ENNReal.ofReal (‖f x‖^p)∂volume) ∧ (∀x,‖f x‖≤1) ∧
      (∀x∈E,∃v∈V,ENNReal.ofReal (δ/3)≤ENNReal.ofReal (lineAverage v 3 f x)) := by
  let δ:ℝ:=1/(10*(m:ℝ))
  classical
  have hδ:0<δ:=by positivity
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm
  have hsmall:δ≤1/10:=by
    unfold δ
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hsm:2*δ≤1/(m:ℝ):=by
    unfold δ
    field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne'] <;> norm_num
  obtain ⟨G,v,L,hCount,hL,hV,hInj⟩:=actual_projective_grid hm Z hRep hDim
  obtain ⟨e,c,hc,hcf,he,hMap⟩:=actual_linear_split L hL
  let R:ℝ:=1+3*∑q∈G,‖(e (v q)).1‖
  have hR:0<R:=by
    unfold R
    positivity
  have hV' (q:Fin k→Fin m) (hq:q∈G):3*‖(e (v q)).1‖≤R:=by
    have H:=Finset.single_le_sum (f:=fun q=>‖(e (v q)).1‖) (fun _ _=>norm_nonneg _) hq
    unfold R
    linarith
  let A:=c*(addHaar:Measure (LinearMap.ker L)) (ball 0 R)
  have hA:0<A:=pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' (measure_ball_pos _ _ hR).ne')
  have hAf:A≠⊤:=ENNReal.mul_ne_top hcf measure_ball_lt_top.ne
  let E0:Set (Ambient (k+1)):=⋃q∈G,gridOutputBox q δ
  have hE0:MeasurableSet E0:=MeasurableSet.biUnion G.finite_toSet.countable (fun q _=>gridOutputBox_measurable q δ)
  let E:Set (Ambient n):=e ⁻¹' (ball 0 R×ˢE0)
  let f:=liftedCubeTest e R (3*δ)
  let V:=G.image v
  have hVE:(V:Set (Ambient n))⊆Z:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    exact (hV q hq).1
  have hJ:V.card=G.card:=Finset.card_image_of_injective G hInj
  refine ⟨V,f,E,G.card,A,hVE,hJ,(Finset.card_le_univ G).trans_eq (by simp),hCount,hA,hAf,
    measurable_const.indicator (liftedCube_measurable e R (3*δ)),(measurableSet_ball.prod hE0).preimage e.toContinuousLinearEquiv.continuous.measurable,?_,?_,?_,?_,?_⟩
  · unfold E
    rw [actual_linear_split_preimage_volume e hMap _ _ measurableSet_ball hE0,gridOutputUnion_volume hm hδ hsm]
    unfold A
    rw [←mul_assoc]
  · intro p hp
    rw [liftedCubeTest_lintegral_pow e R (3*δ) hp]
    unfold liftedCube
    rw [actual_linear_split_preimage_volume e hMap _ _ measurableSet_ball (cubeSet_measurable _ _),
      cubeSet_volume _ (by positivity)]
    apply (mul_le_mul' (mul_le_mul' le_rfl (ker_ball_volume_growth L hR)) le_rfl).trans_eq
    unfold A
    rw [show 2*(3*δ)=6*δ by ring]
    congr 1
    ac_rfl
  · intro p hp
    rw [liftedCubeTest_lintegral_pow e R (3*δ) hp]
    unfold liftedCube
    rw [actual_linear_split_preimage_volume e hMap _ _ measurableSet_ball (cubeSet_measurable _ _),cubeSet_volume _ (by positivity)]
    exact ENNReal.mul_pos (ENNReal.mul_pos hc.ne' (measure_ball_pos _ _ (by positivity:0<2*R)).ne').ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity:0<2*(3*δ))).ne')
  · intro x
    unfold f liftedCubeTest
    by_cases hx:x∈liftedCube e R (3*δ) <;> simp [hx]
  · intro x hx
    have hxK:‖(e x).1‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx.1
    have hxE:L x∈E0:=by rw [←he];exact hx.2
    obtain ⟨q,hq,hQ⟩:= (mem_iUnion₂.mp hxE)
    have hVq:L (v q)=gridDirection q:=(hV q hq).2
    have H:=liftedGrid_averages e he hR hδ hsmall q x (v q) hQ hVq hxK (hV' q hq)
    have hv:v q∈V:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
    refine ⟨v q,hv,?_⟩
    rw [H.1]
    exact ENNReal.ofReal_le_ofReal (gridSmallBall_pos_lower hm hδ hsmall q hQ)

end
end R604
