module
public import R552.ActualSmallForwardRectangle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForward_top_integrable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {x Y : ℝ} (hx : 0≤x) (hxa : x≤(n+1:ℝ)/2) (hY : 0<Y) :
    IntegrableOn (fun s:ℝ=>(smallForwardFullH n hn p ((s:ℂ)+(Y:ℂ)*Complex.I)).im)
      (Ioc x ((n+1:ℝ)/2)) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  intro s hs
  have hy : (s:ℂ)+(Y:ℂ)*Complex.I∈upperHalfPlane := by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,hY]
  have H := smallForwardFullH_continuousAt_upper hn p hp hy
    (by simpa [Complex.add_re,Complex.mul_re] using hx.trans hs.1)
    (by simp [Complex.add_re,Complex.mul_re]; linarith [hs.2,show 0≤(n:ℝ) by positivity])
  have hc : Continuous (fun s:ℝ=>(s:ℂ)+(Y:ℂ)*Complex.I) := Complex.continuous_ofReal.add continuous_const
  have HH : ContinuousAt (fun t:ℝ=>smallForwardFullH n hn p ((t:ℂ)+(Y:ℂ)*Complex.I)) s := by
    change Tendsto (smallForwardFullH n hn p ∘ fun t:ℝ=>(t:ℂ)+(Y:ℂ)*Complex.I) (𝓝 s) (𝓝 (smallForwardFullH n hn p ((s:ℂ)+(Y:ℂ)*Complex.I)))
    exact H.tendsto.comp (hc.tendsto s)
  exact (Complex.continuous_im.continuousAt.comp HH).continuousWithinAt

theorem smallForward_top_bound {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {ε : ℝ} (hε : 0<ε) :
    ∃ Y₀>0,∀ x Y : ℝ,0<x→x<(n+1:ℝ)/2→Y₀≤Y →
      (∫ y in Ioc 0 Y,-(smallForwardFullH n hn p ((x:ℂ)+(y:ℂ)*Complex.I)).re)
        ≤((n+1:ℝ)/2-x)*(smallForwardC n p+ε) := by
  obtain ⟨Y₀,hY₀,hB⟩ := smallForward_upper_uniform hn p hp hε
  refine ⟨Y₀,hY₀,?_⟩
  intro x Y hx hxa hy
  have hY : 0<Y := hY₀.trans_le hy
  rw [smallForward_rectangle_identity hn p hp hx hxa hY]
  have hi := smallForward_top_integrable hn p hp hx.le hxa.le hY
  have hC : IntegrableOn (fun _ : ℝ=>smallForwardC n p+ε) (Ioc x ((n+1:ℝ)/2)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  calc
    _≤ ∫ s in Ioc x ((n+1:ℝ)/2),smallForwardC n p+ε := by
      apply setIntegral_mono_on hi hC measurableSet_Ioc
      intro s hs
      let w : ℂ := (s:ℂ)+(Y:ℂ)*Complex.I
      have hw : w∈upperHalfPlane := by simp [w,upperHalfPlane,Complex.add_im,Complex.mul_im,hY]
      have H := hB w (by simpa [w,Complex.add_re,Complex.mul_re] using hx.le.trans hs.1.le)
        (by simp [w,Complex.add_re,Complex.mul_re]; linarith [hs.2,show 0≤(n:ℝ) by positivity])
        (by simpa [w,Complex.add_im,Complex.mul_im] using hy)
      have H' := (Complex.abs_im_le_norm (smallForwardH n hn p w-Complex.I*(smallForwardC n p:ℝ))).trans_lt H
      rw [smallForwardFullH_upper_eq hn p hw]
      simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,one_mul,zero_add] at H'
      linarith [(abs_lt.mp H').2]
    _=_ := by simp [Real.volume_Ioc,measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr hxa.le)]

theorem smallForwardC_nonneg {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    0≤smallForwardC n p := by
  by_contra! h
  obtain ⟨Y,hY,hB⟩ := smallForward_top_bound hn p hp (ε:= -(smallForwardC n p)/2) (by linarith)
  let x := (n+1:ℝ)/4
  have hx : 0<x := by positivity
  have hxa : x<(n+1:ℝ)/2 := by unfold x; linarith [show 0≤(n:ℝ) by positivity]
  have H := hB x Y hx hxa le_rfl
  have hpos : 0≤∫ y in Ioc 0 Y,-(smallForwardFullH n hn p ((x:ℂ)+(y:ℂ)*Complex.I)).re := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro y hy
    exact neg_nonneg.mpr (smallForwardFullH_nonpositive hn p hp
      (by simp [smallForwardHalfStrip,Complex.add_re,Complex.mul_re,hx,hxa]))
  exact (not_lt_of_ge (hpos.trans H)) (mul_neg_of_pos_of_neg (sub_pos.mpr hxa) (by linarith))

theorem smallForwardA_mass_half {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    IntegrableOn (smallForwardA n hn p) (Ioi 0) ∧
      (∫ y in Ioi 0,smallForwardA n hn p y)≤(n+1:ℝ)/2*smallForwardC n p := by
  let a := (n+1:ℝ)/2
  let A := smallForwardA n hn p
  let μ := volume.restrict (Ioi (0:ℝ))
  let x (i : ℕ) := a/(i+2)
  let Y (i : ℕ) := (i:ℝ)+1
  let F (i : ℕ) (y : ℝ) := (Ioc 0 (Y i)).indicator (fun t=>-(smallForwardFullH n hn p ((x i:ℂ)+(t:ℂ)*Complex.I)).re) y
  have ha : 0<a := by positivity
  have hx (i : ℕ) : 0<x i := by unfold x; positivity
  have hxa (i : ℕ) : x i<a := by
    apply (div_lt_iff₀ (by positivity : 0<(i:ℝ)+2)).mpr
    nlinarith [ha,mul_nonneg ha.le (show 0≤(i:ℝ) by positivity)]
  have hY (i : ℕ) : 0<Y i := by unfold Y; positivity
  have hFnon (i : ℕ) (y : ℝ) : 0≤F i y := by
    unfold F
    by_cases h : y∈Ioc 0 (Y i)
    · rw [Set.indicator_of_mem h]
      exact neg_nonneg.mpr (smallForwardFullH_nonpositive hn p hp
        (by simp [smallForwardHalfStrip,Complex.add_re,Complex.mul_re,hx i,show x i<(n+1:ℝ)/2 from hxa i]))
    · rw [Set.indicator_of_notMem h]
  have hc (i : ℕ) : Continuous (fun y:ℝ=>-(smallForwardFullH n hn p ((x i:ℂ)+(y:ℂ)*Complex.I)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let z : ℂ := (x i:ℂ)+(y:ℂ)*Complex.I
    have hz : z∈smallForwardStrip n := by
      simp [z,smallForwardStrip,Complex.add_re,Complex.mul_re,hx i]
      have H := hxa i
      unfold a at H
      linarith [H,show 0≤(n:ℝ) by positivity]
    have H := (smallForwardFullH_analytic hn p hp z hz).continuousAt
    have hcz : Continuous (fun t:ℝ=>(x i:ℂ)+(t:ℂ)*Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have HH : ContinuousAt (fun t:ℝ=>smallForwardFullH n hn p ((x i:ℂ)+(t:ℂ)*Complex.I)) y := by
      change Tendsto (smallForwardFullH n hn p ∘ fun t:ℝ=>(x i:ℂ)+(t:ℂ)*Complex.I) (𝓝 y) (𝓝 (smallForwardFullH n hn p z))
      exact H.tendsto.comp (hcz.tendsto y)
    exact (Complex.continuous_re.continuousAt.comp HH).neg
  have hFm (i : ℕ) : Measurable (F i) := (hc i).measurable.indicator measurableSet_Ioc
  have hFi (i : ℕ) : Integrable (F i) μ := by
    have H : IntegrableOn (fun y:ℝ=>-(smallForwardFullH n hn p ((x i:ℂ)+(y:ℂ)*Complex.I)).re) (Ioc 0 (Y i)) :=
      (hc i).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr H).mono_measure Measure.restrict_le_self
  have hInt (i : ℕ) : ∫ y,F i y ∂μ=∫ y in Ioc 0 (Y i), -(smallForwardFullH n hn p ((x i:ℂ)+(y:ℂ)*Complex.I)).re := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hXt : Tendsto x atTop (𝓝 0) := by
    have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
    have HH := H.const_mul a
    simpa [x,Function.comp_def,div_eq_mul_inv,Nat.cast_add] using HH
  have hYt : Tendsto Y atTop atTop := tendsto_atTop_mono (fun i=>by unfold Y; linarith) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hLim : ∀ᵐ y∂μ,Tendsto (fun i=>F i y) atTop (𝓝 (A y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0<y := hy
    have H := smallForward_left_re_limit hn p hp hy'.ne'
    have hZ : Tendsto (fun i=>(x i:ℂ)+(y:ℂ)*Complex.I) atTop
        (𝓝[smallForwardHalfStrip n] ((y:ℂ)*Complex.I)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using ((Complex.continuous_ofReal.tendsto 0).comp hXt).add_const ((y:ℂ)*Complex.I),?_⟩
      exact Eventually.of_forall fun i=>by simp [smallForwardHalfStrip,Complex.add_re,Complex.mul_re,hx i,
        show x i<(n+1:ℝ)/2 from hxa i]
    have HH := (H.comp hZ).neg
    simp only [neg_neg] at HH
    apply HH.congr'
    filter_upwards [hYt.eventually_ge_atTop y] with i hi
    change -(smallForwardFullH n hn p ((x i:ℂ)+(y:ℂ)*Complex.I)).re=F i y
    unfold F
    rw [Set.indicator_of_mem (show y∈Ioc 0 (Y i) from ⟨hy',hi⟩)]
  have hFat : (∫⁻ y,ENNReal.ofReal (A y) ∂μ)≤liminf (fun i=>∫⁻ y,ENNReal.ofReal (F i y) ∂μ) atTop := by
    have H := lintegral_liminf_le (μ:=μ) (u:=atTop) (f:=fun i y=>ENNReal.ofReal (F i y)) (fun i=>ENNReal.measurable_ofReal.comp (hFm i))
    apply le_trans _ H
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hLim] with y hy
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hy).liminf_eq.symm
  have hCap (ε : ℝ) (hε : 0<ε) :
      ∫⁻ y,ENNReal.ofReal (A y) ∂μ ≤ ENNReal.ofReal (a*(smallForwardC n p+ε)) := by
    obtain ⟨Y₀,hY₀,hB⟩ := smallForward_top_bound hn p hp hε
    have hE : ∀ᶠ i in atTop, (∫⁻ y,ENNReal.ofReal (F i y) ∂μ) ≤ ENNReal.ofReal (a*(smallForwardC n p+ε)) := by
      filter_upwards [hYt.eventually_ge_atTop Y₀] with i hi
      rw [←ofReal_integral_eq_lintegral_ofReal (hFi i) (Eventually.of_forall (hFnon i)),hInt]
      apply ENNReal.ofReal_le_ofReal
      exact (hB (x i) (Y i) (hx i) (hxa i) hi).trans
        (mul_le_mul_of_nonneg_right (by change a-x i≤a; linarith [hx i]) (by linarith [smallForwardC_nonneg hn p hp]))
    exact hFat.trans (liminf_le_of_frequently_le' hE.frequently)
  have hB : ∫⁻ y,ENNReal.ofReal (A y) ∂μ ≤ ENNReal.ofReal (a*smallForwardC n p) := by
    have H : Continuous (fun ε:ℝ=>ENNReal.ofReal (a*(smallForwardC n p+ε))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hT : Tendsto (fun ε:ℝ=>ENNReal.ofReal (a*(smallForwardC n p+ε))) (𝓝[>] (0:ℝ))
        (𝓝 (ENNReal.ofReal (a*smallForwardC n p))) := by
      simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact ge_of_tendsto hT ((show ∀ᶠ ε in 𝓝[>] (0:ℝ),ε∈Ioi (0:ℝ) from self_mem_nhdsWithin).mono (fun ε hε=>hCap ε hε))
  have hAi : Integrable A μ :=
    ⟨(smallForwardA_measurable hn p hp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (smallForwardA_nonneg hn p hp))).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hAi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hAi (Eventually.of_forall (smallForwardA_nonneg hn p hp))] at hB
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [smallForwardC_nonneg hn p hp])).mp hB

end R552
