module

public import Gap.Moving.PrimitiveMellin
public import Gap.Moving.ActualCentralLinear
public import Gap.Endpoint.ActualTemporalActivation

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Moving

open YauGap.Endpoint

/-- On the actual central band the primitive splits into the early
uncapped heat and the exact positive-time scale tail. -/
theorem actual_central_primitive_split {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    v t x ≤ scaleCeiling s t/(2^52 : ℝ) →
      IntegrableOn (fun l => H l x) (Ioo 0 t) ∧
      scalePrimitive v t x = (∫ l in Ioo 0 t, H l x)+v t x/96 := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let m := fun l => saturatedScale s U heatCutoff d l x
  let H := actualMovingDensity hn p pair hε b u q
  let g := fun l => v l x/l
  let k := fun l => timeKernel t l*m l/l
  let J := Ioo 0 t
  change v t x ≤ scaleCeiling s t/(2^52 : ℝ) → IntegrableOn (fun l => H l x) J ∧
    scalePrimitive v t x = (∫ l in J, H l x)+v t x/96
  intro hv
  have hTemp := actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx hv
  have htU' : t ≤ U := by dsimp only [U]; linarith only [ht,htU]
  have hdP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
    by_cases hi : l ∈ Ioc 0 U
    · change 0 ≤ actualScaleInput hn p pair hε b u q l x
      rw [actualScaleInput_eq hn p pair hε b u q hi]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right hi).symm
  have hc : ContinuousOn (fun l => H l x) (Ioc 0 U) := fun l hl =>
    (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
  have hdM : Measurable (fun l => d l x) := hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hm : Measurable m := by
    have hCeil : Measurable (scaleCeiling s) := by unfold scaleCeiling; fun_prop
    unfold m saturatedScale
    exact Measurable.ite measurableSet_Iic
      (hCeil.mul (heatCutoff_smooth.continuous.measurable.comp ((measurable_id.mul hdM).div hCeil))) hCeil
  have hm₀ (l : ℝ) (hl : 0 < l) : 0 ≤ m l := by
    by_cases hU : l ≤ U
    · dsimp only [m,saturatedScale]
      rw [ite_eq_left hU]
      have hCeil := (scaleCeiling_pos hs hl).le
      exact mul_nonneg hCeil (heatCutoff_nonneg (div_nonneg (mul_nonneg hl.le (hdP l hl)) hCeil))
    · dsimp only [m,saturatedScale]
      rw [ite_eq_right hU]
      exact (scaleCeiling_pos hs hl).le
  have hMi (r : ℝ) (hr : 0 < r) : IntegrableOn (fun l => m l/l^97) (Ioi r) :=
    saturatedScale_integrable (U := U) hs hdP hdM hr
  have hMel := scaleAverage_primitive_lintegral hm hm₀ hMi ht
  have hInt : IntegrableOn g J := hTemp.2.1
  have hg₀ : 0 ≤ᵐ[volume.restrict J] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hlU : 2*l ≤ ε^2/32 := by linarith only [hl.2,htU]
    exact div_nonneg (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 hlU hx).1.le hl.1.le
  obtain ⟨B,hB,hBH⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  have hHi : IntegrableOn (fun l => H l x) J := by
    have hi : IntegrableOn (fun _ : ℝ => B) J := integrableOn_const measure_Ioo_lt_top.ne
    have hCS : ContinuousOn (fun l => H l x) J := hc.mono (fun l hl => ⟨hl.1,hl.2.le.trans htU'⟩)
    apply hi.mono' (hCS.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    rw [Real.norm_of_nonneg (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl.1 hx).le]
    rw [← actualScaleInput_eq hn p pair hε b u q ⟨hl.1,hl.2.le.trans htU'⟩]
    exact hBH l ⟨hl.1,hl.2.le.trans htU'⟩ x hx
  have hK₁ (l : ℝ) (hl : l ∈ J) : k l = H l x := by
    have hlU := hl.2.le.trans htU'
    have hlin := (actual_raw_scale_small_ceiling hn p pair hs hε hb hM u q hq hq₀ hu hl.1 hlU hx
      (hTemp.1 l ⟨hl.1,hl.2.le⟩)).2
    change m l = l*H l x at hlin
    dsimp only [k]
    rw [timeKernel_eq_one hl.1 hl.2.le,hlin,one_mul,mul_div_cancel_left₀ _ hl.1.ne']
  have hK₂ (l : ℝ) (hl : l ∈ Ioi t) : k l = t^96*(m l/l^97) := by
    have hl₀ := ht.trans hl
    dsimp only [k]
    rw [timeKernel_eq_power ht.le hl₀ hl.le,div_pow,show l^97=l^96*l by ring]
    ring
  have hD : Disjoint (Ioc 0 t) (Ioi t) := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.not_ge h₁.2)
  have hSplit : Ioc 0 t ∪ Ioi t = Ioi 0 := by
    ext l
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans h
    · intro h
      rcases le_or_gt l t with hh | hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr hh
  have hHi₀ : 0 ≤ᵐ[volume.restrict J] fun l => H l x :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl =>
      (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl.1 hx).le
  have hTi₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => t^96*(m l/l^97) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => mul_nonneg (pow_nonneg ht.le _)
      (div_nonneg (hm₀ l (ht.trans hl)) (pow_nonneg (ht.trans hl).le _))
  have hT := (hMi t ht).const_mul (t^96)
  change (∫⁻ l in J, ENNReal.ofReal (g l)) = ∫⁻ l in Ioi 0, ENNReal.ofReal (k l) at hMel
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hg₀,← hSplit,lintegral_union measurableSet_Ioi hD,
    ← restrict_Ioo_eq_restrict_Ioc] at hMel
  have h₁ : (∫⁻ l in J, ENNReal.ofReal (k l)) = ENNReal.ofReal (∫ l in J, H l x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hHi hHi₀]
    apply lintegral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun l hl => congrArg ENNReal.ofReal (hK₁ l hl)
  have h₂ : (∫⁻ l in Ioi t, ENNReal.ofReal (k l)) = ENNReal.ofReal (v t x/96) := by
    have he : (∫ l in Ioi t, t^96*(m l/l^97)) = v t x/96 := by
      rw [integral_const_mul]
      change _ = (96*t^96*∫ l in Ioi t, m l/l^97)/96
      ring
    rw [← he,ofReal_integral_eq_lintegral_ofReal hT hTi₀]
    apply lintegral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun l hl => congrArg ENNReal.ofReal (hK₂ l hl)
  rw [h₁,h₂,← ENNReal.ofReal_add (integral_nonneg_of_ae hHi₀) (div_nonneg
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1.le (by norm_num))] at hMel
  exact ⟨hHi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg₀)
    (add_nonneg (integral_nonneg_of_ae hHi₀) (div_nonneg
      (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1.le (by norm_num)))).mp hMel⟩

end YauGap.Moving
