module
public import R604.ActualLowerLinearChart

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section

theorem gridOutside_shift {k m:ℕ} {δ:ℝ} (hδ:δ≤1/10) (q:Fin k→Fin m)
    {x:Ambient (k+1)} (hx:x∈gridOutputBox q δ) {t:ℝ} (ht:3 < |t|):
    x-t • gridDirection q∉cubeSet (k+1) (3*δ) := by
  intro h
  have h0:=h 0
  change |x 0-t*1|<3*δ at h0
  rw [mul_one] at h0
  have H:=abs_lt.mp h0
  have ht' := abs_lt.mpr (show -3<t ∧ t<3 from
    ⟨by linarith [H.2,hx.1,hx.2.1],by linarith [H.1,hx.1,hx.2.1]⟩)
  linarith

theorem liftedGrid_averages {n k m:ℕ} {L:Ambient n→ₗ[ℝ] Ambient (k+1)}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient (k+1))) (he:∀x,(e x).2=L x)
    {R δ:ℝ} (hR:0<R) (hδ:0<δ) (hsmall:δ≤1/10)
    (q:Fin k→Fin m) (x v:Ambient n) (hX:L x∈gridOutputBox q δ)
    (hV:L v=gridDirection q) (hx:‖(e x).1‖<R) (hv:3*‖(e v).1‖≤R):
    lineAverage v 3 (liftedCubeTest e R (3*δ)) x=
      lineAverage (gridDirection q) 3 (cubeTest (k+1) (3*δ)) (L x) ∧
    lineHilbertTruncation v (1/4) (liftedCubeTest e R (3*δ)) x=
      lineHilbertTruncation (gridDirection q) (1/4) (cubeTest (k+1) (3*δ)) (L x) := by
  have hShift(t:ℝ) : liftedCubeTest e R (3*δ) (x-t • v)=
      cubeTest (k+1) (3*δ) (L x-t • gridDirection q):=by
    by_cases ht:|t|≤3
    · rw [←hV]
      exact liftedCubeTest_eq_on_shift e he hR x v t hx
        ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hv)
    · have H:=gridOutside_shift hsmall q hX (lt_of_not_ge ht)
      rw [cubeTest,indicator_of_notMem H]
      apply liftedCubeTest_zero_of_image_off e he
      rw [map_sub,map_smul,hV]
      exact H
  constructor
  · unfold lineAverage
    simp_rw [hShift]
  · unfold lineHilbertTruncation
    simp_rw [hShift]

/-- Exact input/output mass and simultaneous lower bounds for both real
operators, on every projective carrier of dimension at least k.
The common Haar factor cancels in norm ratios. The only dimension loss
in the input mass is the fixed 2^n transverse-ball enlargement. -/
theorem actual_projective_smalltest {n k m:ℕ} (hm:0<m) (Z:Set (Ambient n))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k):
    ∃ (V:Finset (Ambient n)) (f:Ambient n→ℂ) (E:Set (Ambient n))
      (J:ℕ) (A:ℝ≥0∞),
      let δ:=1/(10*(m:ℝ))
      (V:Set (Ambient n))⊆Z ∧ V.card=J ∧ J≤m^k ∧ m^k≤n*J ∧
      0<A ∧ A≠⊤ ∧ Measurable f ∧ MeasurableSet E ∧
      volume E = A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k ∧
      (∀p:ℝ,0<p→(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume)≤(2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1)) ∧
      (∀x∈E,ENNReal.ofReal (δ/3)≤lineMaximal V f x ∧
        ENNReal.ofReal ((2*δ)/(3*Real.pi))≤lineHilbertMaximal V f x) := by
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
    measurable_const.indicator (liftedCube_measurable e R (3*δ)),(measurableSet_ball.prod hE0).preimage e.toContinuousLinearEquiv.continuous.measurable,?_,?_,?_⟩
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
  · intro x hx
    have hxK:‖(e x).1‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hx.1
    have hxE:L x∈E0:=by rw [←he];exact hx.2
    obtain ⟨q,hq,hQ⟩:= (mem_iUnion₂.mp hxE)
    have hVq:L (v q)=gridDirection q:=(hV q hq).2
    have H:=liftedGrid_averages e he hR hδ hsmall q x (v q) hQ hVq hxK (hV' q hq)
    have hv:v q∈V:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
    constructor
    · unfold lineMaximal
      apply (ENNReal.ofReal_le_ofReal (gridSmallBall_pos_lower hm hδ hsmall q hQ)).trans
      rw [←H.1]
      exact le_iSup_of_le (v q) (le_iSup_of_le hv (le_iSup_of_le 3 (le_iSup_of_le (by norm_num:0<(3:ℝ)) le_rfl)))
    · unfold lineHilbertMaximal
      apply (ENNReal.ofReal_le_ofReal (gridSmallBall_hilbert_lower hm hδ hsmall q hQ)).trans
      rw [←H.2]
      exact le_iSup_of_le (v q) (le_iSup_of_le hv (le_iSup_of_le (1/4) (le_iSup_of_le (by norm_num:0<(1/4:ℝ)) le_rfl)))

end
end R604
