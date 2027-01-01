module
public import R604.ActualHLStrongTwo
public import R604.ActualLineScaling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace R604
open MeasureTheory Set Metric
open scoped ENNReal Topology
noncomputable section

def realLineIso : ℝ≃ₗᵢ[ℝ] Ambient 1 where
  toLinearEquiv:={
    toFun:=fun x=>WithLp.toLp 2 (fun _:Fin 1=>x)
    invFun:=fun z=>z 0
    left_inv:=fun x=>rfl
    right_inv:=fun z=>by ext i;fin_cases i;rfl
    map_add':=fun x y=>by ext i;rfl
    map_smul':=fun c x=>by ext i;rfl }
  norm_map':=fun x=>by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs];rfl

def realCenteredHL (g:ℝ→ℝ≥0∞) (x:ℝ):ℝ≥0∞ :=
  HL.posMax 0 (fun z:Ambient 1=>g (realLineIso.symm z)) (realLineIso x)

theorem realCenteredHL_measurable (g:ℝ→ℝ≥0∞):Measurable (realCenteredHL g) :=
  (HL.posMax_measurable (by norm_num) _).comp realLineIso.continuous.measurable

theorem realLineIso_ball_preimage (x:ℝ) (r:ℝ) :
    realLineIso ⁻¹' ball (realLineIso x) r=ball x r := by
  ext y
  simp

/-- All real intervals, exactly their physical Lebesgue averages. -/
theorem realCenteredHL_ball_average_le (g:ℝ→ℝ≥0∞) (hg:Measurable g) (x:ℝ)
    {r:ℝ} (hr:0<r) :
    (∫⁻y in ball x r,g y)/ENNReal.ofReal (2*r) ≤ realCenteredHL g x := by
  let e:=realLineIso
  let G:=fun z:Ambient 1=>g (e.symm z)
  have hG:Measurable G:=hg.comp e.symm.continuous.measurable
  have hAvg:=HL.posAvg_le_max (g:=G) (x:=e x) (y:=e x) hr (α:=0) (by simp)
  have hBall:e ⁻¹' ball (e x) r=ball x r:=realLineIso_ball_preimage x r
  have hInt:(∫⁻y in ball x r,g y)=∫⁻z in ball (e x) r,G z:=by
    rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball,
      ←e.measurePreserving.lintegral_comp (hG.indicator measurableSet_ball)]
    apply lintegral_congr
    intro y
    change (ball x r).indicator g y=(ball (e x) r).indicator G (e y)
    by_cases h:y∈ball x r
    · have h':e y∈ball (e x) r:=by rw [←hBall] at h;exact h
      rw [indicator_of_mem h,indicator_of_mem h'];simp [G]
    · have h':e y∉ball (e x) r:=by rw [←hBall] at h;exact h
      simp [h,h']
  have hVol:volume (ball (e x) r)=volume (ball x r):=by
    rw [←e.measurePreserving.map_eq,Measure.map_apply e.continuous.measurable measurableSet_ball,hBall]
  unfold HL.posBallAvg at hAvg
  rw [←hInt,hVol,Real.volume_ball] at hAvg
  exact hAvg

theorem realCenteredHL_weak (g:ℝ→ℝ≥0∞) (hg:Measurable g)
    (hFin:(∫⁻x,g x ∂volume)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) :
    volume {x:ℝ|c<realCenteredHL g x}≤3*(∫⁻x,g x ∂volume)/c := by
  let e:=realLineIso
  let G:=fun z:Ambient 1=>g (e.symm z)
  have hG:Measurable G:=hg.comp e.symm.continuous.measurable
  have hInt:(∫⁻z,G z ∂volume)=∫⁻x,g x ∂volume:=e.symm.measurePreserving.lintegral_comp hg
  have H:=HL.centered_weak_11 (d:=1) (by decide) G (hInt.symm ▸ hFin) hc hct
  rw [hInt, pow_one] at H
  let B:Set (Ambient 1):={z|c<HL.posMax 0 G z}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const (HL.posMax_measurable (by norm_num) _)
  have hSet:{x:ℝ|c<realCenteredHL g x}=e ⁻¹' B:=rfl
  rw [hSet,e.measurePreserving.measure_preimage hB.nullMeasurableSet]
  exact H

theorem realCenteredHL_strong_two (g:ℝ→ℝ) (hg:Measurable g) (hn:∀x,0≤g x)
    (hFin:(∫⁻x,ENNReal.ofReal (g x^2) ∂volume)≠⊤) :
    (∫⁻x,(realCenteredHL (fun t=>ENNReal.ofReal (g t)) x)^2 ∂volume)≤
      24*(∫⁻x,ENNReal.ofReal (g x^2) ∂volume) := by
  let e:=realLineIso
  let G:=fun z:Ambient 1=>g (e.symm z)
  have hG:Measurable G:=hg.comp e.symm.continuous.measurable
  have hInt:(∫⁻z,ENNReal.ofReal (G z^2) ∂volume)=(∫⁻x,ENNReal.ofReal (g x^2) ∂volume):=
    e.symm.measurePreserving.lintegral_comp ((hg.pow_const 2).ennreal_ofReal)
  have H:=HL.actual_centered_HL_strong_two hG (fun z=>hn _) (hInt.symm ▸ hFin)
  rw [hInt,pow_one,show (8:ℝ≥0∞)*3=24 by norm_num] at H
  have hM:Measurable (fun z:Ambient 1=> (HL.posMax 0 (fun z=>ENNReal.ofReal (G z)) z)^2) :=
    (HL.posMax_measurable (by norm_num) _).pow_const 2
  have he:(∫⁻x,(realCenteredHL (fun t=>ENNReal.ofReal (g t)) x)^2 ∂volume)=
      ∫⁻z,(HL.posMax 0 (fun z=>ENNReal.ofReal (G z)) z)^2 ∂volume:=
    e.measurePreserving.lintegral_comp hM
  exact he.trans_le H

/-- Real all-radius hard interval average dominated pointwise by the
true ENNReal HL supremum. For non-integrable slices the Bochner
integral defaults to zero, so no false finiteness premise is used. -/
theorem realHardAverage_le_HL (g:ℝ→ℝ) (hg:Measurable g) (hn:∀x,0≤g x)
    (x:ℝ) {r:ℝ} (hr:0<r) :
    ENNReal.ofReal ((2*r)⁻¹ * ∫ t in -r..r,g (x-t))≤
      realCenteredHL (fun t=>ENNReal.ofReal (g t)) x := by
  rw [intervalIntegral.integral_comp_sub_left,show x-(-r)=x+r by ring,
    intervalIntegral.integral_of_le (by linarith)]
  have heq:volume.restrict (Ioc (x-r) (x+r))=volume.restrict (ball x r):=by
    rw [Real.ball_eq_Ioo,restrict_Ioo_eq_restrict_Ioc]
  rw [heq]
  by_cases hi:Integrable g (volume.restrict (ball x r))
  · rw [ENNReal.ofReal_mul (by positivity : 0≤(2*r)⁻¹),
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    have h:=realCenteredHL_ball_average_le (fun t=>ENNReal.ofReal (g t)) hg.ennreal_ofReal x hr
    rw [div_eq_mul_inv,←ENNReal.ofReal_inv_of_pos (by positivity:0<2*r),mul_comm] at h
    -- The previous rewrite may instead be made explicitly at the target.
    exact h
  · rw [integral_undef hi,mul_zero,ENNReal.ofReal_zero]
    exact zero_le

end
end R604
