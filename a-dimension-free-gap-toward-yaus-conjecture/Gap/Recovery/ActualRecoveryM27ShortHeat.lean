module

public import Gap.Recovery.ActualRecoveryM27Wedge
public import Gap.Moving.HeatErrorMoments
public import Gap.Recovery.ActualRecoveryForwardHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat
open scoped ENNReal ContDiff NNReal Topology Interval

/-- Integration of the actual restricted forward density to the shorter
time, retaining the exact factor r^(49/100) and the physical s. -/
theorem recovery_short_heat_primitive {n : ℕ} {F : Amb n→ℝ}
    {s t r D : ℝ} (hs : 0<s) (ht : 0<t) (hr : 0<r) (hD : 0≤D) (x : Amb n)
    (hHeat : ∀ l∈Ioc 0 (r*t),
      heatApply (Heat.kernel n) l F x ≤ D*(s/t)*(t/l)^(51/100:ℝ)) :
    positiveHeatPrimitive n (r*t) F x ≤ ENNReal.ofReal (D*s*r^(49/100:ℝ)/(49/100)) := by
  let a := (51/100:ℝ)
  let V := D*(s/t)*t^a
  have hV : 0≤V := by unfold V; positivity
  have hrt : 0<r*t := mul_pos hr ht
  have hEq (l : ℝ) (hl : l∈Ioc 0 (r*t)) : D*(s/t)*(t/l)^a=V*l^(-a) := by
    rw [Real.div_rpow ht.le hl.1.le,Real.rpow_neg hl.1.le]
    unfold V
    ring
  have hI0 : IntervalIntegrable (fun l : ℝ => l^(-a)) volume 0 (r*t) :=
    intervalIntegral.intervalIntegrable_rpow' (by unfold a; norm_num)
  have hI : Integrable (fun l : ℝ => V*l^(-a)) (volume.restrict (Ioc 0 (r*t))) := by
    exact (hI0.1.const_mul V)
  have hP : ∀ᵐ l ∂volume.restrict (Ioc 0 (r*t)),0≤V*l^(-a) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun l hl => mul_nonneg hV (Real.rpow_nonneg hl.1.le _)
  unfold positiveHeatPrimitive
  apply le_trans (b:=∫⁻ l in Ioc 0 (r*t),ENNReal.ofReal (V*l^(-a)))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 (r*t)))] with l hl
    exact ENNReal.ofReal_le_ofReal ((hHeat l hl).trans_eq (hEq l hl))
  · rw [← ofReal_integral_eq_lintegral_ofReal hI hP, integral_const_mul,
      ← intervalIntegral.integral_of_le hrt.le,integral_rpow (Or.inl (by unfold a; norm_num))]
    rw [show -a+1=(49/100:ℝ) by unfold a; norm_num,Real.zero_rpow (by norm_num : (49/100:ℝ)≠0),
      sub_zero,Real.mul_rpow hr.le ht.le]
    apply ENNReal.ofReal_le_ofReal
    unfold V a
    have hT : t^(51/100:ℝ)*t^(49/100:ℝ)=t := by
      rw [← Real.rpow_add ht,show (51/100:ℝ)+49/100=1 by norm_num,Real.rpow_one]
    calc
      _ = (D*s*r^(49/100:ℝ)/(49/100))*(t^(51/100:ℝ)*t^(49/100:ℝ))/t := by ring
      _ = _ := by rw [hT,mul_div_cancel_right₀ _ ht.ne']
      _ ≤ _ := le_rfl


variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s : ℝ}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The original support cutoff bounds the squared signed charge by the
same true restricted common law, giving the small-fraction primitive
needed for the differentiated local charge. -/
theorem actual_recovery_M27_charge_heat
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    {t r D w : ℝ} (ht : 0<t) (htU : 2*t≤Q.U) (hr : 0<r) (hr₁ : r≤1)
    (hSmall : 16*Real.exp 1920000*(2^52:ℝ)*t^48≤1)
    (hD : 0≤D) (hw : 0<w) (b η : Amb n→ℝ) (hb : ContDiff ℝ ∞ b)
    (hηm : Measurable η)
    (hSupp : ∀ x,‖x‖=Real.sqrt n → 0<η x → x∈centralBand (1/8) 16 s Q.scale t)
    (hBound : ∀ᵐ x ∂weighted ρ,0<η x → w≤Q.weight x ∧ |b x|≤D) :
    ∀ᵐ x ∂round n,
      positiveHeatPrimitive n (r*t) (fun y=>ρ y*({y | 0<η y}.indicator b y)^2) x≤
        ENNReal.ofReal ((D^2/w)*(24*16*Real.exp 1935000)*s*r^(49/100:ℝ)/(49/100)) := by
  let B := centralBand (1/8) 16 s Q.scale t
  let S := {x | 0<η x}
  let e := S.indicator b
  let F x := ρ x*(e x)^2
  let G := commonBandVolumeDensity Q B
  let K := D^2/w
  have hK : 0≤K := div_nonneg (sq_nonneg _) hw.le
  have hB : MeasurableSet B := Transport.band_measurable Q hs.le (1/8) 16 t
  have hS : MeasurableSet S := measurableSet_lt measurable_const hηm
  have hiF : Integrable F (round n) := by
    have he : F=S.indicator (fun x=>ρ x*(b x)^2) := by
      funext x
      by_cases hx : x∈S <;> simp [F,e,hx]
    rw [he]
    exact (round_integrable_of_continuous (pair.1.continuous.mul (hb.continuous.pow 2))).indicator hS
  have hiG : Integrable G (round n) := Q.bandVolumeDensity_integrable hs.le hB
  have hDom : F≤ᵐ[round n] K • G := by
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [round_support n,hAC.ae_le hBound] with x hx hBx
    have hρ : 0≤ρ x := (pair.2.2.2 x hx).1.le
    by_cases hxS : x∈S
    · have hh := hBx hxS
      have hxb : x∈B := hSupp x hx hxS
      change ρ x*e x^2≤ K*G x
      rw [show e x=b x from indicator_of_mem hxS _,show G x=ρ x*Q.weight x from indicator_of_mem hxb _]
      have hSq : b x^2≤D^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh.2 2
      have hUp : D^2=K*w := by unfold K; field_simp
      rw [hUp] at hSq
      refine (mul_le_mul_of_nonneg_left (hSq.trans (mul_le_mul_of_nonneg_left hh.1 hK)) hρ).trans_eq ?_
      ring
    · change ρ x*e x^2≤K*G x
      rw [show e x=0 from indicator_of_notMem hxS _,zero_pow (by norm_num:2≠0),mul_zero]
      apply mul_nonneg hK
      by_cases hxb : x∈B
      · rw [show G x=ρ x*Q.weight x from indicator_of_mem hxb _]
        exact mul_nonneg hρ ((Q.weight_bounded hs.le).1 x)
      · rw [show G x=0 from indicator_of_notMem hxb _]
  filter_upwards [round_support n] with x hx
  have hG := recovery_short_heat_primitive (F:=G) hs ht hr
    (D:=24*16*Real.exp 1935000) (by positivity) x
  have hH (l : ℝ) (hl : l∈Ioc 0 (r*t)) :
      heatApply (Heat.kernel n) l G x≤(24*16*Real.exp 1935000)*(s/t)*(t/l)^(51/100:ℝ) := by
    have hl' : l∈Ioc 0 t := ⟨hl.1,hl.2.trans (mul_le_of_le_one_left ht.le hr₁)⟩
    rw [← common_measureHeat_eq_bandVolume Q hs.le hB hl.1]
    refine (Q.restricted_band_heat hs (by norm_num : (0:ℝ)<1/8) (by norm_num : (1:ℝ)/8≤16)
      ht htU hSmall hl' hx).trans ?_
    apply mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤24*16*Real.exp 1935000) (div_nonneg hs.le ht.le)) (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _))
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num)))
  refine (positiveHeatPrimitive_mono_source hn hx hiF (hiG.const_mul K) hDom).trans ?_
  change positiveHeatPrimitive n (r*t) (K • G) x≤_
  rw [positiveHeatPrimitive_smul n hK]
  refine (mul_le_mul' le_rfl (hG hH)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hK]
  congr 1
  unfold K
  ring

end YauGap.Recovery
