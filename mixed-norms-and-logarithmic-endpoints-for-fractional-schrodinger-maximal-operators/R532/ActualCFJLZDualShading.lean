module
public import R532.ActualCFJLZClosedSquare
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Literal dual line, its physical center for a label, and genuine
Lebesgue planar shading by open disks in ℂ. -/
def cfjlzDualLine (s:ℝ)(z:ℝ×ℝ):Set ℂ:=
  {p|p.im=s*z.1-z.2*p.re}

def cfjlzShadingCenter (s:ℝ)(z:ℝ×ℝ)(v:ℝ):ℂ:=
  ⟨s*v,s*z.1-z.2*(s*v)⟩

def cfjlzShading {A:Type*}(s δ:ℝ)(z:ℝ×ℝ)(v:A→ℝ)(L:Finset A):Set ℂ:=
  ⋃ a∈L,Metric.ball (cfjlzShadingCenter s z (v a)) (s*δ)

def cfjlzLabelBox (s δ F v b:ℝ):Set ℂ:=
  Complex.measurableEquivRealProd ⁻¹'
    (Icc (s*v-s*δ) (s*v+s*δ) ×ˢ Icc (s*b-(F+1)*(s*δ)) (s*b+(F+1)*(s*δ)))

theorem cfjlzShadingCenter_mem_line (s:ℝ)(z:ℝ×ℝ)(v:ℝ):
    cfjlzShadingCenter s z v∈cfjlzDualLine s z:=rfl

theorem cfjlzShading_measurable {A:Type*}(s δ:ℝ)(z:ℝ×ℝ)(v:A→ℝ)(L:Finset A):
    MeasurableSet (cfjlzShading s δ z v L):=by
  unfold cfjlzShading
  exact L.finite_toSet.measurableSet_biUnion (fun a ha=>Metric.isOpen_ball.measurableSet)

theorem cfjlzShading_disjoint {A:Type*}{s δ:ℝ}(hs:0<s)(hδ:0<δ)
    (z:ℝ×ℝ)(v:A→ℝ){a b:A}(h:10*δ≤|v a-v b|):
    Disjoint (Metric.ball (cfjlzShadingCenter s z (v a)) (s*δ))
      (Metric.ball (cfjlzShadingCenter s z (v b)) (s*δ)):=by
  have H:10*(s*δ)≤dist (cfjlzShadingCenter s z (v a)) (cfjlzShadingCenter s z (v b)):=by
    have ha:=Complex.abs_re_le_norm (cfjlzShadingCenter s z (v a)-cfjlzShadingCenter s z (v b))
    change |s*v a-s*v b|≤_ at ha
    rw [←mul_sub,abs_mul,abs_of_pos hs] at ha
    rw [dist_eq_norm]
    exact (by nlinarith only [mul_le_mul_of_nonneg_left h hs.le] : 10*(s*δ) ≤ s*|v a-v b|).trans ha
  rw [Set.disjoint_left]
  intro w hw hw'
  have hT:=dist_triangle_left (cfjlzShadingCenter s z (v a)) (cfjlzShadingCenter s z (v b)) w
  have h1:=Metric.mem_ball.mp hw
  have h2:=Metric.mem_ball.mp hw'
  linarith only [H,hT,h1,h2,mul_pos hs hδ]

theorem cfjlzShading_area {A:Type*}{s δ:ℝ}(hs:0<s)(hδ:0<δ)
    (z:ℝ×ℝ)(v:A→ℝ)(L:Finset A)
    (hSep:∀a∈L,∀b∈L,a≠b→10*δ≤|v a-v b|):
    (volume:Measure ℂ).real (cfjlzShading s δ z v L)=Real.pi*(s*δ)^2*(L.card:ℝ):=by
  unfold cfjlzShading
  have H(a:A):(volume:Measure ℂ).real (Metric.ball (cfjlzShadingCenter s z (v a)) (s*δ))=Real.pi*(s*δ)^2:=by
    rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg hs.le hδ.le)]
    simp [mul_comm]
  rw [measureReal_biUnion_finset
    (fun a ha b hb hab=>cfjlzShading_disjoint hs hδ z v (hSep a ha b hb hab))
    (fun _ _=>Metric.isOpen_ball.measurableSet)]
  · simp_rw [H];simp [mul_comm]

theorem cfjlzLabelBox_measurable (s δ F v b:ℝ):MeasurableSet (cfjlzLabelBox s δ F v b):=
  Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem cfjlzLabelBox_measure {s δ F:ℝ}(hs:0<s)(hδ:0<δ)(hF:1≤F)(v b:ℝ):
    (volume:Measure ℂ) (cfjlzLabelBox s δ F v b)=ENNReal.ofReal (4*(F+1)*(s*δ)^2):=by
  unfold cfjlzLabelBox
  rw [←Measure.map_apply Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc),
    Complex.volume_preserving_equiv_real_prod.map_eq]
  change (volume:Measure ℝ).prod (volume:Measure ℝ) (_ ×ˢ _) = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  have H₁:s*v+s*δ-(s*v-s*δ)=2*(s*δ):=by ring
  have H₂:s*b+(F+1)*(s*δ)-(s*b-(F+1)*(s*δ))=2*(F+1)*(s*δ):=by ring
  rw [H₁,H₂,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

theorem cfjlzShading_label_box {s δ F:ℝ}(hs:0<s)(hδ:0<δ)(hF:1≤F)
    (z:ℝ×ℝ)(v b:ℝ)(hInc:|z.1-z.2*v-b|≤F*δ):
    Metric.ball (cfjlzShadingCenter s z v) (s*δ)⊆cfjlzLabelBox s δ F v b:=by
  intro w hw
  have hN:=Metric.mem_ball.mp hw
  rw [dist_eq_norm] at hN
  have hx:|w.re-s*v|<s*δ:=(Complex.abs_re_le_norm _).trans_lt hN
  have hy:|w.im-(s*z.1-z.2*(s*v))|<s*δ:=(Complex.abs_im_le_norm _).trans_lt hN
  have hZ:|s*z.1-z.2*(s*v)-s*b|≤F*(s*δ):=by
    rw [show s*z.1-z.2*(s*v)-s*b=s*(z.1-z.2*v-b) by ring,abs_mul,abs_of_pos hs]
    nlinarith only [mul_le_mul_of_nonneg_left hInc hs.le]
  have hY:|w.im-s*b|≤(F+1)*(s*δ):=by
    calc
      _=|(w.im-(s*z.1-z.2*(s*v)))+(s*z.1-z.2*(s*v)-s*b)|:=by congr 1;ring
      _≤_:=abs_add_le _ _
      _≤_:=by nlinarith only [hy,hZ]
  change w.re∈Icc (s*v-s*δ) (s*v+s*δ) ∧ w.im∈Icc (s*b-(F+1)*(s*δ)) (s*b+(F+1)*(s*δ))
  exact ⟨⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩,
    ⟨by linarith [(abs_le.mp hY).1],by linarith [(abs_le.mp hY).2]⟩⟩

theorem cfjlzShading_union_label_upper {A:Type*}[DecidableEq A]{s δ F:ℝ}(hs:0<s)(hδ:0<δ)(hF:1≤F)
    (T:Finset (ℝ×ℝ))(v b:A→ℝ)(L:ℝ×ℝ→Finset A)
    (hInc:∀z∈T,∀a∈L z,|z.1-z.2*v a-b a|≤F*δ):
    (volume:Measure ℂ).real (⋃ z∈T,cfjlzShading s δ z v (L z))≤
      4*(F+1)*(s*δ)^2*((T.biUnion L).card:ℝ):=by
  let Q:=T.biUnion L
  let E:=⋃ a∈Q,cfjlzLabelBox s δ F (v a) (b a)
  have hFin:(volume:Measure ℂ) E≠⊤:=by
    apply measure_biUnion_ne_top Q.finite_toSet
    intro a ha
    rw [cfjlzLabelBox_measure hs hδ hF]
    exact ENNReal.ofReal_ne_top
  have hSub:(⋃ z∈T,cfjlzShading s δ z v (L z))⊆E:=by
    intro w hw
    simp only [Set.mem_iUnion,cfjlzShading] at hw
    obtain ⟨z,hz,a,ha,hw⟩:=hw
    exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_biUnion.mpr ⟨z,hz,ha⟩,
      cfjlzShading_label_box hs hδ hF z (v a) (b a) (hInc z hz a ha) hw⟩
  apply (measureReal_mono hSub hFin).trans
  calc
    _≤∑ a∈Q,(volume:Measure ℂ).real (cfjlzLabelBox s δ F (v a) (b a)):=measureReal_biUnion_finset_le Q _
    _=4*(F+1)*(s*δ)^2*(Q.card:ℝ):=by
      simp_rw [Measure.real,cfjlzLabelBox_measure hs hδ hF,ENNReal.toReal_ofReal (by positivity : 0≤4*(F+1)*(s*δ)^2)]
      simp [mul_comm]

end
end R532
