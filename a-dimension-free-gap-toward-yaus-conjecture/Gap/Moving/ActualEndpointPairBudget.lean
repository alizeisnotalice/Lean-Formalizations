module

public import Gap.Moving.EndpointTimePairing
public import Gap.Moving.ActualMovingBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

set_option maxHeartbeats 1050000 in
/-- The endpoint of (W:9), after exchanging the receiving band with an
arbitrary finite nonnegative spherical source. -/
theorem actual_moving_endpoint_pair_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T)
    (hTU : 2*T ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, (∫⁻ l in Ioi (Real.exp w),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l*l)*
        (∫⁻ y, positiveKernel n (l,x,y) ∂ν)) ∂σ (Real.exp w)) ≤
        ENNReal.ofReal ((96/94 : ℝ)*(bandLogTimeConstant c₀ C₀)*s)*ν univ := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := fun t => σ₀.restrict (centralBand c₀ C₀ s v t)
  let I := Iic (Real.log T)
  let C := ENNReal.ofReal ((96/94 : ℝ)*(bandLogTimeConstant c₀ C₀)*s)
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  have hσ₀ := obstacleMeasure_support p pair u b
  obtain ⟨S,hS,hEq⟩ := exists_measurable_actual_band hn p pair hs hε hb hM u q hq hq₀ hu c₀ C₀ T hTU
  let A₀ := {r : (ℝ × ℝ × Amb n) × Amb n | (r.1.1,r.2) ∈ S}
  let k := fun r : (ℝ × ℝ × Amb n) × Amb n => positiveKernel n (r.1.2.1,r.1.2.2,r.2)
  let H := fun r : ℝ × ℝ × Amb n => ∫⁻ x, A₀.indicator k (r,x) ∂σ₀
  have hA₀ : MeasurableSet A₀ := hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hk : Measurable k := (positiveKernel_measurable hn).comp (by fun_prop)
  have hH : Measurable H := (hk.indicator hA₀).lintegral_prod_right'
  have hHt (t : ℝ) (ht : t ∈ Ioc 0 T) (l : ℝ) (y : Amb n) :
      H (t,l,y) = ∫⁻ x, positiveKernel n (l,y,x) ∂σ t := by
    let Γ := centralBand c₀ C₀ s v t
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    rw [Metric.mem_sphere,dist_zero_right] at hx
    have hU : t < ε^2/32 := by linarith only [ht.1,ht.2,hTU]
    have hv : Measurable (v t) :=
      (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1 hU.le hx).2.2.1.continuous.measurable
    have hΓ : MeasurableSet Γ := (measurableSet_le measurable_const hv).inter
      (measurableSet_le hv measurable_const)
    change (∫⁻ x, A₀.indicator k ((t,l,y),x) ∂σ₀) =
      ∫⁻ x, positiveKernel n (l,y,x) ∂σ₀.restrict Γ
    rw [← lintegral_indicator hΓ]
    apply lintegral_congr_ae
    filter_upwards [hσ₀] with x hx
    have he := hEq t ht x hx
    change ((t,x) ∈ S) ↔ x ∈ Γ at he
    by_cases hX : x ∈ Γ
    · rw [indicator_of_mem (show ((t,l,y),x) ∈ A₀ from he.mpr hX),indicator_of_mem hX]
    · rw [indicator_of_notMem (show ((t,l,y),x) ∉ A₀ from fun ha => hX (he.mp ha)),indicator_of_notMem hX]
  let Q := fun r : ℝ × Amb n => movingPareto (fun z => ENNReal.ofReal (z*Real.exp r.1)*
    H (Real.exp r.1,z*Real.exp r.1,r.2))
  have hQ : Measurable Q := by
    unfold Q movingPareto
    have hZ : Measurable (fun r : (ℝ × Amb n) × ℝ => ENNReal.ofReal (96/r.2^97)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 97))
    have hT : Measurable (fun r : (ℝ × Amb n) × ℝ => Real.exp r.1.1) :=
      Real.measurable_exp.comp (measurable_fst.comp measurable_fst)
    have hL := measurable_snd.mul hT
    have hm : Measurable (fun r : (ℝ × Amb n) × ℝ => ENNReal.ofReal (96/r.2^97)*
        (ENNReal.ofReal (r.2*Real.exp r.1.1)*H (Real.exp r.1.1,r.2*Real.exp r.1.1,r.1.2))) :=
      hZ.mul ((ENNReal.measurable_ofReal.comp hL).mul
        (hH.comp (hT.prodMk (hL.prodMk (measurable_snd.comp measurable_fst)))))
    exact hm.lintegral_prod_right' (ν := volume.restrict (Ioi (1:ℝ)))
  have ht (w : ℝ) (hw : w ∈ I) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _, (Real.le_log_iff_exp_le hT).mp hw⟩
  change (∫⁻ w in I, ∫⁻ x, (∫⁻ l in Ioi (Real.exp w),
    ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l*l)*
      (∫⁻ y, positiveKernel n (l,x,y) ∂ν)) ∂σ (Real.exp w)) ≤ C*ν univ
  have hSwap : (∫⁻ w in I, ∫⁻ x, (∫⁻ l in Ioi (Real.exp w),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp w) l*l)*
        (∫⁻ y, positiveKernel n (l,x,y) ∂ν)) ∂σ (Real.exp w)) =
      ∫⁻ w in I, ∫⁻ y, Q (w,y) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
    rw [endpoint_time_pairing hn (Real.exp_pos w)]
    apply lintegral_congr
    intro y
    exact congrArg movingPareto (funext fun z =>
      congrArg (fun k => ENNReal.ofReal (z*Real.exp w)*k) (hHt _ (ht w hw) _ y).symm)
  rw [hSwap,lintegral_lintegral_swap hQ.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Amb n, C ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν] with y hy
      have he := (actual_moving_heat_budget hn p pair hs hε hb hM u q hq hq₀ hu
        hc hcc hT hTU hsmall hy).2
      change (∫⁻ w in I, movingPareto (fun z => ENNReal.ofReal ((z*Real.exp w)*
        measureHeat (σ (Real.exp w)) (z*Real.exp w) y))) ≤ C at he
      refine le_of_eq_of_le ?_ he
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
      unfold Q movingPareto
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
      have hL := mul_pos (zero_lt_one.trans hz) (Real.exp_pos w)
      have hσ : ∀ᵐ x ∂σ (Real.exp w), ‖x‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
      rw [hHt _ (ht w hw),lintegral_positiveKernel_eq hn hσ hL hy,← ENNReal.ofReal_mul hL.le]
    _ = C*ν univ := lintegral_const _

end YauGap.Moving
