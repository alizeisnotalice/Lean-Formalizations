module

public import Gap.Geometry.CommonFirstMixedBorel
public import Gap.Geometry.CommonLongBandHeat
public import Gap.Geometry.CommonBandHeatUniform
public import Gap.Moving.ReverseMovingAngle

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_profile_mask (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1)
    (hSupp : ∀ z ∉ Icc a b,h z = 0) :
    CommonMask X (a/4) (96*b) T 1 (commonProfileMask X h) := by
  have hm : Measurable (Function.uncurry (commonProfileMask X h)) :=
    hh.continuous.measurable.comp (common_primitive_borel X B.hs).1
  refine ⟨B.hs,B.hc,B.hcc,B.hT,B.hU,B.small,hm,?_⟩
  intro t ht
  refine ⟨zero_le_one,slice_measurable hm t,fun x _ => (hRange _).1,fun x _ => (hRange _).2,?_⟩
  intro x hx hx'
  have hb := ha.trans_le hab
  have hSm : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall
  exact hSupp _ (fun he => hx' (common_time_active_band X B.hs ht.1 (B.time ht).1 hSm hx he))

def commonAngleErrorCoeff (η D C : ℝ) : ℝ :=
  768*(1+η⁻¹)*D*(144*C*Real.exp 1935000)

def commonAngleDilationDecay (v : ℝ → Amb n → ℝ) (s c C t z : ℝ) (x : Amb n) : ℝ :=
  Real.exp (-((max 0 (distBand c C s v t x-240000*z))^2/(2000000000*z)))

set_option maxHeartbeats 1550000 in
theorem common_angle_pareto_row (X : CommonPhysicalSources hn p pair s ι)
    {c C T D : ℝ} {F : ℝ → Amb n → ℝ} (m : CommonMask X c C T D F)
    {w : Amb n → ℝ} (hw : Charge w) (hLaw : raw w = X.law)
    {η t z : ℝ} (hη : 0 < η) (ht : t ∈ Ioc 0 T) (hz : 1 ≤ z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let q := commonAngleErrorCoeff η D C*s*z*commonAngleDilationDecay X.scale s c C t z x
    error hn η (z*t) A (w*F t) x ≤ ENNReal.ofReal q ∧
      reverseError hn η (z*t) A (w*F t) x ≤ ENNReal.ofReal q := by
  intro q
  let U := X.law.restrict (centralBand c C s X.scale t)
  let Q := D*(144*C*Real.exp 1935000)*(s/t)
  let d := commonAngleDilationDecay X.scale s c C t z x
  let g := w*F t
  let l := z*t
  have hM := m.mask _ ht
  have hC := m.hc.trans_le m.hcc
  have hz₀ := zero_lt_one.trans_le hz
  have hl := mul_pos hz₀ ht.1
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hM.hd (by positivity)) (div_nonneg m.hs.le ht.1.le)
  have hd : 0 ≤ d := Real.exp_nonneg _
  have hg := hw.mul hM.charge
  obtain ⟨M,hM₀⟩ := hg.bdd
  have htU := (mul_le_mul_of_nonneg_left ht.2 (show (0:ℝ) ≤ 2 by norm_num)).trans m.hTU
  have hSmall := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
    (show 0 ≤ C*Real.exp 1920000*(2^52:ℝ) by positivity)).trans m.small
  have hSet : MeasurableSet (centralBand c C s X.scale t) := Transport.band_measurable X m.hs.le c C t
  have hHeat (r : ℝ) (hr : 0 < r) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      heatApply (kernel n) r g y ≤ D*measureHeat U r y := by
    unfold U
    rw [← hLaw]
    exact heat_mask hSet hw hM hn hr hy
  have hHalf (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      heatApply (kernel n) (l/2) g y ≤ Q := by
    refine (hHeat _ (half_pos hl) y hy).trans ?_
    have hB := common_band_heat_uniform X m.hs m.hc m.hcc ht.1 (half_pos hl) htU hSmall hy
    have hRat : t/(l/2) ≤ 2 := by
      apply (div_le_iff₀ (half_pos hl)).2
      have htz := mul_le_mul_of_nonneg_right hz ht.1.le
      linarith only [htz]
    have hP : (t/(l/2))^(3/4:ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (div_nonneg ht.1.le (half_pos hl).le) hRat (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
          (show (3/4:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    have hv : measureHeat U (l/2) y ≤ (24*C*Real.exp 1935000)*(s/t)*2 :=
      hB.trans (mul_le_mul_of_nonneg_left (max_le (by norm_num) hP) (mul_nonneg (by positivity) (div_nonneg m.hs.le ht.1.le)))
    refine (mul_le_mul_of_nonneg_left hv hM.hd).trans ?_
    unfold Q
    have hN := mul_nonneg (mul_nonneg hM.hd (mul_nonneg hC.le (Real.exp_nonneg 1935000)))
      (div_nonneg m.hs.le ht.1.le)
    nlinarith only [hN]
  have hFull : heatApply (kernel n) l g x ≤ d^2*Q := by
    refine (hHeat l hl x hx).trans ?_
    have hB := common_long_band_heat_gaussian X m.hs m.hc m.hcc ht.1 htU hSmall hz hx
    refine (mul_le_mul_of_nonneg_left hB hM.hd).trans_eq ?_
    unfold d commonAngleDilationDecay Q distBand
    conv_rhs => rw [pow_two,← Real.exp_add]
    have he (y : ℝ) : -(y^2/(2000000000*z)) + -(y^2/(2000000000*z)) =
        -(y^2/(1000000000*z)) := by ring_nf
    rw [he]
    ring
  have hEq :
      768*(1+η⁻¹)*l*Q*d = q := by
    unfold q commonAngleErrorCoeff l Q
    field_simp [ht.1.ne']
    ring
  constructor
  · unfold error
    rw [← hEq]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2
      (row_replace hn pair hη hl hg.meas hM₀ hg.pos hQ hd hHalf hx hFull))
  · unfold reverseError
    rw [← hEq]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2
      (row_replace_reverse hn pair hη hl hg.meas hM₀ hg.pos hQ hd hHalf hx hFull))

end YauGap.Geometry
