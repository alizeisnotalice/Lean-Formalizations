module

public import Gap.Moving.HighReceivingSimple
public import Gap.Moving.HeatErrorMoments

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace YauGap.Moving

/-- Positive Mellin integral with the genuine kernel across its short
and long heat-time ranges. -/
theorem timeKernel_full_mellin {t a : ℝ} (ht : 0 < t) (ha₁ : -1 < a) (ha₂ : a < 95) :
    (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l*l^a)) =
      ENNReal.ofReal (t^(a+1)*((a+1)⁻¹+(95-a)⁻¹)) := by
  have hAp := timeKernel_short_moment (a := a+1) (p := 0) ht (by linarith only [ha₁])
  have hAn := timeKernel_long_moment (a := a+1) ht le_rfl (by linarith only [ha₂])
  have hShort (l : ℝ) (hl : l ∈ Ioo 0 t) :
      timeKernel t l*(t/l)^(0:ℝ)*l^(a+1)/l = timeKernel t l*l^a := by
    rw [Real.rpow_zero,mul_one,Real.rpow_add hl.1,Real.rpow_one,← mul_assoc,mul_div_cancel_right₀ _ hl.1.ne']
  have hLong (l : ℝ) (hl : l ∈ Ioi t) : timeKernel t l*l^(a+1)/l = timeKernel t l*l^a := by
    have hl₀ := ht.trans hl
    rw [Real.rpow_add hl₀,Real.rpow_one,← mul_assoc,mul_div_cancel_right₀ _ hl₀.ne']
  have hI₁ := hAp.1.congr_fun (fun l hl => hShort l hl) measurableSet_Ioo
  have hI₂ := hAn.1.congr_fun (fun l hl => hLong l hl) measurableSet_Ioi
  have hK (l : ℝ) (hl : 0 < l) : 0 ≤ timeKernel t l*l^a := by
    unfold timeKernel
    positivity
  have hA₁ : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun l => timeKernel t l*l^a :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => hK l hl.1
  have hA₂ : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => timeKernel t l*l^a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => hK l (ht.trans hl)
  have hD : Disjoint (Ioc 0 t) (Ioi t) := disjoint_left.mpr (fun _ ha hb => hb.not_ge ha.2)
  have hU : Ioc 0 t ∪ Ioi t = Ioi 0 := by
    ext l
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans h
    · intro h
      rcases le_or_gt l t with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr h'
  rw [← hU,lintegral_union measurableSet_Ioi hD,← restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hI₁ hA₁,← ofReal_integral_eq_lintegral_ofReal hI₂ hA₂,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hA₁) (integral_nonneg_of_ae hA₂),
    ← setIntegral_congr_fun measurableSet_Ioo hShort,← setIntegral_congr_fun measurableSet_Ioi hLong,
    hAp.2,hAn.2,sub_zero]
  have hLongMoment : t^96*t^(a+1-96) = t^(a+1) := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [hLongMoment,show (96:ℝ)-(a+1)=95-a by ring]
  congr 1
  ring

set_option maxHeartbeats 950000 in
/-- Pointwise high-band budgets for the finite moving heat primitive and
its integrated physical gradient. These are the two terms used in (W:17). -/
theorem actual_high_receiving_mellin {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ ε^2/32) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    let J := Ioo 0 (cutoffTime t)
    (∫⁻ l in J, ENNReal.ofReal (timeKernel t l*measureHeat μ l x)) ≤ ENNReal.ofReal ((96/95:ℝ)*K*s*t^N) ∧
    ENNReal.ofReal (Real.sqrt t)*(∫⁻ l in J, ENNReal.ofReal (timeKernel t l*‖gradS (measureHeat μ l) x‖)) ≤
      ENNReal.ofReal ((384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N)) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*K
  let J := Ioo 0 (cutoffTime t)
  let P : ℝ → ℝ := fun l => timeKernel t l
  let C₀' := K*(s/t)*t^N
  let C₁' := Real.sqrt B*(s/t)*Real.sqrt (t^N)
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s → _ ∧ _
  intro hμ hy
  have hC₀ := hc.trans_le hcc
  have hK : 0 ≤ K := by unfold K bandHeatConstant; positivity
  have hC₀' : 0 ≤ C₀' := by unfold C₀'; positivity
  have hC₁' : 0 ≤ C₁' := by unfold C₁'; positivity
  have hP (l : ℝ) (hl : 0 < l) : 0 ≤ P l := by unfold P timeKernel; positivity
  have hmP : Measurable P := by unfold P timeKernel; fun_prop
  have h₁ : (∫⁻ l in J, ENNReal.ofReal (P l*measureHeat μ l x)) ≤
      ∫⁻ l in J, ENNReal.ofReal C₀'*ENNReal.ofReal (P l) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have h := (actual_high_receiving_simple hn p pair hs hε hb hM u q hq hq₀ hu
      hc hcc ht hl.1 htU hsmall hl.2.le hCut N hN hLog hx hμ hy).1
    rw [← ENNReal.ofReal_mul hC₀',mul_comm C₀' (P l)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (hP l hl.1))
  have h₂ : (∫⁻ l in J, ENNReal.ofReal (P l*‖gradS (measureHeat μ l) x‖)) ≤
      ∫⁻ l in J, ENNReal.ofReal C₁'*ENNReal.ofReal (P l*l^(-(1/2:ℝ))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have h := (actual_high_receiving_simple hn p pair hs hε hb hM u q hq hq₀ hu
      hc hcc ht hl.1 htU hsmall hl.2.le hCut N hN hLog hx hμ hy).2
    rw [← ENNReal.ofReal_mul hC₁']
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left h (hP l hl.1)).trans_eq ?_
    change P l*(C₁'/Real.sqrt l) = C₁'*(P l*l^(-(1/2:ℝ)))
    rw [Real.rpow_neg hl.1.le,Real.sqrt_eq_rpow]
    ring
  have hsub : J ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self
  have hM₀ : (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (P l)) = ENNReal.ofReal ((96/95:ℝ)*t) := by
    have := timeKernel_full_mellin (a := 0) ht (by norm_num) (by norm_num)
    simp only [Real.rpow_zero,mul_one,zero_add,sub_zero,Real.rpow_one] at this
    exact this.trans (congrArg ENNReal.ofReal (by ring))
  have hM₁ : (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (P l*l^(-(1/2:ℝ)))) =
      ENNReal.ofReal ((384/191:ℝ)*Real.sqrt t) := by
    rw [timeKernel_full_mellin ht (by norm_num) (by norm_num),Real.sqrt_eq_rpow]
    congr 1
    rw [show -(1/2:ℝ)+1 = 1/2 by norm_num]
    ring
  refine ⟨?_,?_⟩
  · refine h₁.trans ((lintegral_mono_set hsub).trans_eq ?_)
    have hm : Measurable (fun l => ENNReal.ofReal (P l)) := ENNReal.measurable_ofReal.comp hmP
    rw [lintegral_const_mul _ hm,hM₀,← ENNReal.ofReal_mul hC₀']
    congr 1
    unfold C₀'
    field_simp
    ring
  · refine (mul_le_mul_right (h₂.trans (lintegral_mono_set hsub)) _).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hM₁,← ENNReal.ofReal_mul hC₁',
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
    congr 1
    change Real.sqrt t*(C₁'*(384/191*Real.sqrt t)) = (384/191:ℝ)*Real.sqrt B*s*Real.sqrt (t^N)
    have hE : Real.sqrt t*(C₁'*(384/191*Real.sqrt t)) = (Real.sqrt t)^2*C₁'*(384/191) := by ring
    rw [hE,Real.sq_sqrt ht.le]
    unfold C₁'
    field_simp

end YauGap.Moving
