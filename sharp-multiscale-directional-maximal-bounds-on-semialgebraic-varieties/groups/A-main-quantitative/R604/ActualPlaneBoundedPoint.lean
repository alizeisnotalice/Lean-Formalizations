module
public import R604.ActualPlanePowerInput
public import R604.ActualPlaneSharpLower
@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_plane_point_lower_bounded {a b:ℕ}{v:Ambient b}(hv:‖v‖=1)
    {P:PlaneMatrix (a+b)}
    (hR:planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})
    (T:ℝ){r:ℝ}(hr:0<r){g:Ambient b→ℂ}(hg:Measurable g)(hG:∀x,‖g x‖≤1)
    (x:Ambient (a+b))(hx:‖(actualAmbientProduct a b x).1‖<T-r):
    actualPlaneLowerFactor a*ENNReal.ofReal (lineAverage v r g (actualAmbientProduct a b x).2)≤
      ENNReal.ofReal (planeAverage (a+1) P (2*r) (actualPlaneProductInput T g) x):=by
  apply actual_plane_product_point_lower hv hR T hr hg x hx
  have hf:=actualPlaneProductInput_measurable (a:=a) T hg
  have hE:Measurable (actualPlaneProductEmbed (a:=a) v):=(actualPlaneProductEmbed_isometry hv).continuous.measurable
  let S:=ball (0:Ambient (a+1)) (2*r)
  have hOne:IntegrableOn (fun _:Ambient (a+1)=>(1:ℝ)) S:=integrableOn_const (by finiteness)
  apply hOne.mono'
  · exact ((hf.comp (measurable_const.sub hE)).norm).aestronglyMeasurable
  · filter_upwards [] with t
    change ‖‖actualPlaneProductInput T g (x-actualPlaneProductEmbed v t)‖‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact actualPlaneProductInput_bounded T hG _

/-- All bounded fixed-radius witnesses transfer, without requiring any
norm of the positive maximal on Lp in advance. -/
theorem actual_plane_bounded_witness_transfer {a c k:ℕ}(h:k≤(a+1)*c)
    (V:Finset (Ambient (1+c)))(hV:∀v∈V,v∈actualLowerSlopeLineCarrier c k)
    (g:Ambient (1+c)→ℂ)(hg:Measurable g)(hG:∀x,‖g x‖≤1)
    (S:Set (Ambient (1+c)))(hS:MeasurableSet S)(b:ℝ)(hb:0<b)
    (hWitness:∀y∈S,∃v∈V,ENNReal.ofReal b≤ENNReal.ofReal (lineAverage v 3 g y)):
    ∃E:Finset (PlaneMatrix (a+(1+c))),∃f:Ambient (a+(1+c))→ℂ,
      ∃U:Set (Ambient (a+(1+c))),∃L:ℝ,0<L∧
      (∀P∈E,P∈actualPlaneSharpCarrier a c k h∧IsPlaneProjection (a+1) P)∧E.card≤V.card∧
      Measurable f∧MeasurableSet U∧volume U=volume (ball (0:Ambient a) L)*volume S∧
      (∀p:ℝ,0<p→(∫⁻x,ENNReal.ofReal (‖f x‖^p))=((2:ℝ≥0∞)^a*volume (ball (0:Ambient a) L))*
        ∫⁻y,ENNReal.ofReal (‖g y‖^p))∧
      (∀x∈U,actualPlaneLowerFactor a*ENNReal.ofReal b≤planeMaximal (a+1) E f x):=by
  let W:=V.image actualUnitDirection
  have hV0:∀v∈V,v≠0:=fun v hv=>projectiveRep_ne_zero (actualPlaneSharpCarrier_line_input c k v (hV v hv))
  have hW:∀w∈W,‖w‖=1:=by intro w hw;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw;exact actualUnitDirection_norm (hV0 v hv)
  have hLift:∀w∈W,∃P∈actualPlaneSharpCarrier a c k h,IsPlaneProjection (a+1) P∧
      planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•w)}:=by
    intro w hw;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
    exact actualPlaneSharpCarrier_lift_scaled h (hV v hv) (inv_ne_zero (norm_ne_zero_iff.mpr (hV0 v hv)))
  let P:Ambient (1+c)→PlaneMatrix (a+(1+c)):=fun w=>if hw:w∈W then Classical.choose (hLift w hw) else 0
  have hP:∀w∈W,P w∈actualPlaneSharpCarrier a c k h∧IsPlaneProjection (a+1) (P w)∧
      planeRange (P w)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•w)}:=by
    intro w hw;unfold P;rw [dif_pos hw];exact Classical.choose_spec (hLift w hw)
  let E:=W.image P
  let L:ℝ:=1+∑v∈V,3*‖v‖
  let T:ℝ:=2*L
  let f:=actualPlaneProductInput (a:=a) T g
  let U: Set (Ambient (a+(1+c))):=(actualAmbientProduct a (1+c)) ⁻¹' (ball (0:Ambient a) L×ˢS)
  have hL:0<L:=by dsimp [L];positivity
  refine ⟨E,f,U,L,hL,?_,Finset.card_image_le.trans Finset.card_image_le,
    actualPlaneProductInput_measurable T hg,(measurableSet_ball.prod hS).preimage (actualAmbientProduct a (1+c)).continuous.measurable,
    actualPlaneProductInput_product_mass L hS,?_,?_⟩
  · intro Q hQ;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hQ;exact ⟨(hP w hw).1,(hP w hw).2.1⟩
  · intro p hp
    rw [actualPlaneProductInput_mass_power T hg hp]
    have H:=Measure.addHaar_ball_mul_of_pos (volume:Measure (Ambient a)) (0:Ambient a) (by norm_num:0<(2:ℝ)) L
    dsimp [T]; rw [H,ambient_finrank];norm_num
  · intro x hx
    have hu:‖(actualAmbientProduct a (1+c) x).1‖<L:=by simpa [Metric.mem_ball,dist_zero_right] using hx.1
    obtain ⟨v,hv,hOut⟩:=hWitness _ hx.2
    let w:=actualUnitDirection v
    have hw:w∈W:=Finset.mem_image.mpr ⟨v,hv,rfl⟩
    let r:=3*‖v‖
    have hNv:0<‖v‖:=norm_pos_iff.mpr (hV0 v hv)
    have hr:0<r:=by dsimp [r];positivity
    have hrL:r<L:=by
      have H:=Finset.single_le_sum (f:=fun v=>3*‖v‖) (fun _ _=>by positivity) hv
      dsimp [r,L];linarith
    have hux:‖(actualAmbientProduct a (1+c) x).1‖<T-r:=by dsimp [T];linarith
    have hScale:lineAverage w r g (actualAmbientProduct a (1+c) x).2=
        lineAverage v 3 g (actualAmbientProduct a (1+c) x).2:=by
      unfold w actualUnitDirection
      rw [lineAverage_smul v _ r (inv_ne_zero hNv.ne') hr]
      have H:|‖v‖⁻¹| * r=3:=by rw [abs_of_pos (inv_pos.mpr hNv)];dsimp [r];field_simp
      rw [H]
    apply (mul_le_mul' le_rfl hOut).trans
    rw [←hScale]
    apply (actual_plane_point_lower_bounded (hW w hw) (hP w hw).2.2 T hr hg hG x hux).trans
    unfold planeMaximal
    exact le_iSup_of_le (P w) (le_iSup_of_le (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
      (le_iSup_of_le (2*r) (le_iSup_of_le (by positivity) le_rfl)))
end
end R604
