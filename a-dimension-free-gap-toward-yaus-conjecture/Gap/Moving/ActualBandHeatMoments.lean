module

public import Gap.Moving.ActualDensityBandMass
public import Gap.Moving.CompactHeatMoment

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace Function
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

theorem cutoffTime_ge {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) : t ≤ cutoffTime t := by
  unfold cutoffTime
  calc
    t = t^(1:ℝ) := (Real.rpow_one t).symm
    _ ≤ t^(11/12:ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)

theorem tail_mellin {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (∫⁻ l in Ioi (cutoffTime t), ENNReal.ofReal (timeKernel t l/l)) = ENNReal.ofReal (t^8/96) := by
  have hI := timeKernel_long_moment (a := 0) ht (cutoffTime_ge ht ht₁) (by norm_num)
  have hr : (fun l => timeKernel t l*l^(0:ℝ)/l) = fun l => timeKernel t l/l := by
    funext l
    rw [Real.rpow_zero,mul_one]
  rw [hr] at hI
  have hN : 0 ≤ᵐ[volume.restrict (Ioi (cutoffTime t))] fun l => timeKernel t l/l :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => by
      have hlt := (cutoffTime_ge ht ht₁).trans hl.le
      have hl₀ := ht.trans_le hlt
      change 0 ≤ timeKernel t l/l
      rw [timeKernel_eq_power ht.le hl₀ hlt]
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1 hN,hI.2]
  have hP : t^96*(cutoffTime t)^(0-96:ℝ) = t^8 := by
    rw [cutoffTime,← Real.rpow_mul ht.le,← Real.rpow_natCast,← Real.rpow_add ht]
    norm_num
  rw [hP,sub_zero]

set_option maxHeartbeats 1000000 in
/-- Spatially integrate the saturated tail in the original central band.
The Mellin factor is exactly (t^8/96). -/
theorem actual_tail_band_moment {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (ht₁ : t ≤ 1)
    (htU : 2*t ≤ ε^2/32) (hCut : cutoffTime t ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let H := actualMovingDensity hn p pair hε b u q
    let D := (24*C₀*Real.exp 1935000)*(1+auxiliaryCorrectionCoeff ε*U^4)*(M^2*K)*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioc (cutoffTime t) U, timeKernel t l/l*H l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in Ioc (cutoffTime t) U, timeKernel t l/l*H l x) ∂σ) ≤
      ENNReal.ofReal ((D/96)*t^7) := by
  let τ := weighted ρ
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let H := actualMovingDensity hn p pair hε b u q
  let D := (24*C₀*Real.exp 1935000)*(1+auxiliaryCorrectionCoeff ε*U^4)*(M^2*K)*s
  let L := cutoffTime t
  let P := fun l => timeKernel t l/l
  let J := Ioc L U
  let S := sphere (0:Amb n) (Real.sqrt n)
  let F := fun l x => P l*H l x
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, F l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, F l x) ∂σ) ≤ ENNReal.ofReal ((D/96)*t^7)
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  have hσ : ∀ᵐ x ∂σ, x ∈ S := (ae_restrict_of_ae (obstacleMeasure_support p pair u b)).mono
    fun x hx => by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have htL := cutoffTime_ge ht ht₁
  have hL := ht.trans_le htL
  have hP : ContinuousOn P (Icc L U) := by
    have h : ContinuousOn (fun l : ℝ => t/l) (Icc L U) := continuousOn_const.div continuousOn_id
      (fun l hl => (hL.trans_le hl.1).ne')
    apply ((h.pow 96).div continuousOn_id (fun l hl => (hL.trans_le hl.1).ne')).congr
    intro l hl
    unfold P
    rw [timeKernel_eq_power ht.le (hL.trans_le hl.1) (htL.trans hl.1)]
    rfl
  have hH := (actual_moving_heat_jets hn p pair (b := b) hs.le hε hM u q hq hu ht).1
  have hcH : ContinuousOn (uncurry H) (Icc L U ×ˢ S) :=
    hH.comp continuous_swap.continuousOn (fun _ hz => ⟨mem_univ _,htL.trans hz.1.1,hz.1.2⟩)
  have hP' : ContinuousOn (fun r : ℝ × Amb n => P r.1) (Icc L U ×ˢ S) :=
    hP.comp continuousOn_fst (fun _ hr => hr.1)
  have hF : ContinuousOn (uncurry F) (Icc L U ×ˢ S) := hP'.mul hcH
  have hPos (l : ℝ) (hl : L ≤ l) : 0 ≤ P l := by
    have hl₀ := hL.trans_le hl
    unfold P
    rw [timeKernel_eq_power ht.le hl₀ (htL.trans hl)]
    positivity
  have hF₀ (l : ℝ) (hl : l ∈ J) (x : Amb n) (hx : x ∈ S) : 0 ≤ F l x := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact mul_nonneg (hPos l hl.1.le)
      (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu
        (hL.trans hl.1) hx).le
  obtain ⟨P₀,hP₀,hX,_,he⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) (isClosed_sphere)
    hσ hF hF₀
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    have : 0 ≤ K := (sq_nonneg _).trans hqK
    unfold D auxiliaryCorrectionCoeff
    positivity
  have hPmeas : Measurable P := by
    unfold P timeKernel
    fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [he]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, F l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (P l*(D/t)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with l hl
    have hh := actual_long_density_band_mass hn p pair hs hε hb hM u q hq hqK hq₀ hu hE
      hc hcc ht (htL.trans hl.1.le) htU hl.2 hsmall
    change (∫ x, H l x ∂σ) ≤ _ at hh
    have h' : (∫ x, H l x ∂σ) ≤ D/t := hh.trans_eq (by unfold D; ring)
    have he : (∫ x, F l x ∂σ) = P l*(∫ x, H l x ∂σ) := integral_const_mul _ _
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h' (hPos l hl.1.le))
  refine hBound.trans ?_
  have hSub : J ⊆ Ioi L := fun _ hl => hl.1
  refine (lintegral_mono_set hSub).trans_eq ?_
  have hRe : (∫⁻ l in Ioi L, ENNReal.ofReal (P l*(D/t))) =
      ENNReal.ofReal (D/t)*(∫⁻ l in Ioi L, ENNReal.ofReal (P l)) := by
    have hM₀ : Measurable (fun l => ENNReal.ofReal (P l)) := ENNReal.measurable_ofReal.comp hPmeas
    rw [← lintegral_const_mul _ hM₀]
    apply lintegral_congr
    intro l
    rw [← ENNReal.ofReal_mul (div_nonneg hD ht.le),mul_comm]
  rw [hRe,tail_mellin ht ht₁,← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp

end YauGap.Moving
