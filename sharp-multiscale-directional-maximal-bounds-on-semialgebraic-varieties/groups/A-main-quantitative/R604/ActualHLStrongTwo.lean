module
public import R604.ActualHLAperture
public import R604.ActualHLLayercake

@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def maxReal (α:ℝ) (f:X d→ℝ) (x:X d):ℝ :=
  (posMax α (fun z=>ENNReal.ofReal (f z)) x).toReal

def highPart (f:X d→ℝ) (t:ℝ):X d→ℝ≥0∞ :=
  {x:X d|t/2< f x}.indicator (fun x=>ENNReal.ofReal (f x))

lemma posBallAvg_const (c:ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r):
    posBallAvg (fun _=>c) x r=c := by
  unfold posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.mul_div_cancel_right]
  · exact (measure_ball_pos volume x hr).ne'
  · exact measure_ball_lt_top.ne

/-- A genuine actual maximal tail is controlled by the high part of
the input, with the low part's bounded average accounted for explicitly. -/
theorem actualMax_truncated_level_subset {f:X d→ℝ} {α t:ℝ}
    (hα:0≤α) (ht:0< t):
    {x:X d|t < maxReal α f x}⊆
      {x:X d|ENNReal.ofReal (t/2)< posMax α (highPart f t) x} := by
  intro x hx
  have htop:posMax α (fun z=>ENNReal.ofReal (f z)) x≠⊤:=by
    intro H
    dsimp [maxReal] at hx
    rw [H,ENNReal.toReal_top] at hx
    exact (not_lt_of_ge ht.le) hx
  have H : ENNReal.ofReal t< posMax α (fun z=>ENNReal.ofReal (f z)) x :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht.le htop).mpr hx
  obtain ⟨r,hr,y,hxy,havg⟩:=posMax_witness H
  have hpoint (z:X d):ENNReal.ofReal (f z)≤ ENNReal.ofReal (t/2)+highPart f t z:=by
    unfold highPart
    by_cases hz:t/2< f z
    · rw [indicator_of_mem (show z∈{x:X d|t/2< f x} from hz)]
      exact le_add_left (le_refl _)
    · rw [indicator_of_notMem (show z∉{x:X d|t/2< f x} from hz),add_zero]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hz)
  have havg2 := posBallAvg_mono y r hpoint
  rw [posBallAvg_add _ _ measurable_const,posBallAvg_const _ y hr] at havg2
  have hlt : ENNReal.ofReal (t/2)< posBallAvg (highPart f t) y r := by
    apply lt_of_not_ge
    intro hn
    have H':ENNReal.ofReal t< ENNReal.ofReal (t/2)+ENNReal.ofReal (t/2):=
      (havg.trans_le havg2).trans_le (add_le_add_right hn _)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring] at H'
    exact (lt_irrefl _ H')
  exact hlt.trans_le (posAvg_le_max hr hxy)

/-- The high part is genuinely integrable for square-integrable
nonnegative f, without any global L¹ hypothesis on f. -/
theorem highPart_sq_finite {f:X d→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hFin:(∫⁻x,ENNReal.ofReal (f x^2) ∂volume)≠⊤) {t:ℝ} (ht:0<t) :
    (∫⁻x,highPart f t x ∂volume)≠⊤ := by
  have hpt:∀x,highPart f t x≤ENNReal.ofReal (2/t)*ENNReal.ofReal (f x^2):=by
    intro x
    by_cases hx:t/2 < f x
    · unfold highPart
      rw [indicator_of_mem (show x∈{z:X d|t/2 < f z} from hx),
        ←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ht).mpr
      have ht':t*f x≤2*f x^2:=by
        nlinarith only [mul_le_mul_of_nonneg_right hx.le (hn x)]
      linarith
    · unfold highPart
      rw [indicator_of_notMem (show x∉{z:X d|t/2 < f z} from hx)]
      exact zero_le
  have H:=lintegral_mono (μ:=volume) hpt
  rw [lintegral_const_mul _ (hf.pow_const (2:ℕ)).ennreal_ofReal] at H
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) H

theorem actualMax_sq_tail_bound {f:X d→ℝ} (hf:Measurable f) (hfn:∀x,0≤f x)
    (hFin:(∫⁻x,ENNReal.ofReal (f x^2) ∂volume)≠⊤)
    {α:ℝ} (hα:0≤α) {t:ℝ} (ht:0<t) :
    volume {x:X d|t < maxReal α f x}≤
      ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)/t)*
        (∫⁻x in {x|t/2 < f x}, ENNReal.ofReal (f x) ∂volume) := by
  have hd:0<d:=by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact Nat.zero_lt_of_lt i.is_lt
  have hHfin:=highPart_sq_finite hf hfn hFin ht
  have Hweak := aperture_weak_11 hd hα (highPart f t) hHfin
    (ENNReal.ofReal_pos.mpr (by positivity : 0<t/2)) ENNReal.ofReal_ne_top
  have H := (measure_mono (actualMax_truncated_level_subset (f:=f) hα ht)).trans Hweak
  have hEq : (∫⁻z,highPart f t z ∂volume) =
      ∫⁻x in {x|t/2 < f x},ENNReal.ofReal (f x) ∂volume := by
    unfold highPart
    exact lintegral_indicator (show MeasurableSet {x:X d|t/2 < f x} from measurableSet_lt measurable_const hf) _
  rw [hEq] at H
  refine H.trans_eq ?_
  have he:(2*((1+α)^d)*(3:ℝ)^d)/t=((1+α)^d*(3:ℝ)^d)/(t/2):=by ring
  rw [he,ENNReal.ofReal_div_of_pos (by positivity:t/2>0),
    ENNReal.ofReal_mul (pow_nonneg (by linarith :0≤1+α) _),
    ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
  simp only [ENNReal.ofReal_ofNat,div_eq_mul_inv]
  ac_rfl

theorem actualMax_sq_finite_ae {f:X d→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hFin:(∫⁻x,ENNReal.ofReal (f x^2) ∂volume)≠⊤)
    {α:ℝ} (hα:0≤α) :
    ∀ᵐ x ∂volume,posMax α (fun z=>ENNReal.ofReal (f z)) x≠⊤ := by
  have hd:0<d:=by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact Nat.zero_lt_of_lt i.is_lt
  have hHfin:=highPart_sq_finite hf hn hFin (t:=2) (by norm_num)
  have H:=apertureMax_ae_finite hd hα (highPart f 2) hHfin
  filter_upwards [H] with x hx
  have hpt:∀z:X d,ENNReal.ofReal (f z)≤1+highPart f 2 z:=by
    intro z
    unfold highPart
    by_cases hz:(2:ℝ)/2 < f z
    · rw [indicator_of_mem (show z∈{z:X d| (2:ℝ)/2 < f z} from hz)]
      exact le_add_left le_rfl
    · rw [indicator_of_notMem (show z∉{z:X d| (2:ℝ)/2 < f z} from hz),add_zero]
      have h1:f z≤1:=by linarith [le_of_not_gt hz]
      simpa using ENNReal.ofReal_le_ofReal h1
  apply ne_top_of_le_ne_top (b:=1+posMax α (highPart f 2) x) (ENNReal.add_ne_top.mpr ⟨by simp,hx⟩)
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with hy
  · calc
      posBallAvg (fun z=>ENNReal.ofReal (f z)) y r ≤
        posBallAvg (fun z=>1+highPart f 2 z) y r := posBallAvg_mono y r hpt
      _=1+posBallAvg (highPart f 2) y r:=by
        rw [posBallAvg_add _ _ measurable_const,posBallAvg_const _ y hy.1]
      _≤_:=add_le_add le_rfl (posAvg_le_max hy.1 hy.2)
  · exact zero_le

/-- Actual full-radius strong square moment for every nonnegative
measurable square-integrable datum, not merely compact support/L¹. -/
theorem actual_centered_HL_strong_two {f:X d→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hFin:(∫⁻x,ENNReal.ofReal (f x^2) ∂volume)≠⊤) :
    (∫⁻x,(posMax 0 (fun z=>ENNReal.ofReal (f z)) x)^2 ∂volume)≤
      (8*3^d:ℝ≥0∞)*(∫⁻x,ENNReal.ofReal (f x^2) ∂volume) := by
  have hm:Measurable (maxReal 0 f):=(posMax_measurable (by norm_num) _).ennreal_toReal
  have H:=strong_from_truncated_tail hf hm hn (fun _=>ENNReal.toReal_nonneg)
    (p:=2) (C:=2*((1+(0:ℝ))^d)*(3:ℝ)^d) (by norm_num) (by positivity)
    (fun t ht=>actualMax_sq_tail_bound hf hn hFin (by norm_num) ht)
  have hAE:=actualMax_sq_finite_ae hf hn hFin (α:=0) (by norm_num)
  have hEq : (∫⁻x,(posMax 0 (fun z=>ENNReal.ofReal (f z)) x)^2 ∂volume)=
      ∫⁻x,ENNReal.ofReal ((maxReal 0 f x)^2) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [hAE] with x hx
    unfold maxReal
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx]
  rw [hEq]
  convert H using 1 <;> norm_num [ENNReal.ofReal_mul,ENNReal.ofReal_pow,Real.rpow_one]
  ring

end
end R604.HL

end
