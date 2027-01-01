module
public import R604.ActualCurveStrip

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem curve_inv_integrable {a b:ℝ} (ha:0<a) (hab:a<b):
    IntegrableOn (fun s:ℝ=>s⁻¹) (Ioo a b):=by
  have hc:ContinuousOn (fun s:ℝ=>s⁻¹) (Icc a b):=
    continuousOn_id.inv₀ (fun s hs=> (ha.trans_le hs.1).ne')
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem curve_inv_integral {a b:ℝ} (ha:0<a) (hab:a<b):
    (∫s in Ioo a b,s⁻¹)=Real.log (b/a):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab.le]
  exact integral_inv_of_pos ha (ha.trans hab)

theorem curve_inv_lintegral {a b:ℝ} (ha:0<a) (hab:a<b):
    (∫⁻s in Ioo a b,ENNReal.ofReal s⁻¹)=ENNReal.ofReal (Real.log (b/a)):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (curve_inv_integrable ha hab)]
  · rw [curve_inv_integral ha hab]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact inv_nonneg.mpr (ha.trans hs.1).le

def curveInputReal (m:ℝ) (x:Ambient 2):ℝ:=
  (curveStrip m⁻¹ 1 2 0).indicator (fun x=>(x 0)⁻¹) x

def curveInput (m:ℝ) (x:Ambient 2):ℂ:=(curveInputReal m x:ℂ)

theorem curveInputReal_measurable (m:ℝ):Measurable (curveInputReal m):=
  (by fun_prop : Measurable (fun x:Ambient 2=>(x 0)⁻¹)).indicator (curveStrip_measurable _ _ _ _)

theorem curveInput_measurable (m:ℝ):Measurable (curveInput m):=
  Complex.continuous_ofReal.measurable.comp (curveInputReal_measurable m)

theorem curveInputReal_nonneg {m:ℝ} (hm:1<m) (x:Ambient 2):0≤curveInputReal m x:=by
  unfold curveInputReal
  by_cases hx:x∈curveStrip m⁻¹ 1 2 0
  · rw [indicator_of_mem hx]
    exact inv_nonneg.mpr ((inv_pos.mpr (zero_lt_one.trans hm)).trans hx.1).le
  · rw [indicator_of_notMem hx]

theorem curveInputReal_le_inv {m:ℝ} (hm:1<m) (x:Ambient 2) (hx:0<x 0):
    curveInputReal m x≤(x 0)⁻¹:=by
  unfold curveInputReal
  by_cases hs:x∈curveStrip m⁻¹ 1 2 0
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs];exact inv_nonneg.mpr hx.le

theorem curveInputReal_bound {m:ℝ} (hm:1<m) (x:Ambient 2):
    curveInputReal m x≤m:=by
  unfold curveInputReal
  by_cases hx:x∈curveStrip m⁻¹ 1 2 0
  · rw [indicator_of_mem hx]
    have hI:=inv_pos.mpr (zero_lt_one.trans hm)
    have H: (x 0)⁻¹≤ m⁻¹⁻¹:=(inv_le_inv₀ (hI.trans hx.1) hI).mpr hx.1.le
    simpa using H
  · rw [indicator_of_notMem hx];linarith

theorem curveInputReal_zero_off {m:ℝ} (x:Ambient 2) (h:x 0≤m⁻¹ ∨ 1≤x 0):
    curveInputReal m x=0:=by
  apply indicator_of_notMem
  exact fun H=>h.elim (fun h=>not_lt_of_ge h H.1) (fun h=>not_lt_of_ge h H.2.1)

theorem curveInput_lintegral {m:ℝ} (hm:1<m):
    (∫⁻x,ENNReal.ofReal (‖curveInput m x‖^2) ∂volume)=ENNReal.ofReal (4*Real.log m):=by
  let A:=curveStrip m⁻¹ 1 2 0
  have hA:MeasurableSet A:=curveStrip_measurable _ _ _ _
  have hm0:0<m:=zero_lt_one.trans hm
  have hmI:0<m⁻¹:=inv_pos.mpr hm0
  have hmI1:m⁻¹<1:=(inv_lt_one₀ hm0).mpr hm
  have heq:(fun x=>ENNReal.ofReal (‖curveInput m x‖^2))=
      A.indicator (fun x=>ENNReal.ofReal ((x 0)⁻¹^2)):=by
    funext x
    unfold curveInput curveInputReal
    by_cases hx:x∈A
    · rw [indicator_of_mem hx,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hmI.trans hx.1).le)]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Complex.ofReal_zero,norm_zero]
      norm_num
  rw [heq,lintegral_indicator hA]
  unfold A
  rw [curveStrip_lintegral hmI.le (by norm_num:0<(2:ℝ)) (w:=fun s=>ENNReal.ofReal (s⁻¹^2)) (by fun_prop)]
  have hW:(∫⁻s in Ioo m⁻¹ 1,ENNReal.ofReal (s⁻¹^2)*ENNReal.ofReal (2*2*s))=
      ∫⁻s in Ioo m⁻¹ 1,(4:ℝ≥0∞)*ENNReal.ofReal s⁻¹:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0:0<s:=hmI.trans hs.1
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤4)]
    congr 1
    field_simp <;> norm_num
  rw [hW,lintegral_const_mul _ (by fun_prop),curve_inv_lintegral hmI hmI1,←ENNReal.ofReal_ofNat,
    ←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤4)]
  simp [one_div]
  
end
end R604
