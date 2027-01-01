module

public import Gap.Moving.AuxiliaryBandHeat
public import Gap.Moving.MovingHeatJets
public import Gap.Moving.CompactHeatMoment

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Function
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat

private theorem aux_mellin {t : ℝ} (ht : 0 < t) :
    (∫⁻ l in Ioi t, ENNReal.ofReal ((t/l)^96*(l^4:ℝ)/l)) = ENNReal.ofReal (t^4/92) := by
  have hi := timeKernel_long_moment (a := 4) ht le_rfl (by norm_num)
  have he (l : ℝ) (hl : l ∈ Ioi t) :
      timeKernel t l*l^(4:ℝ)/l = (t/l)^96*(l^4:ℝ)/l := by
    rw [timeKernel_eq_power ht.le (ht.trans hl) hl.le,show l^(4:ℝ) = l^(4:ℕ) from Real.rpow_natCast l 4]
  have hj := hi.1.congr_fun (fun l hl => he l hl) measurableSet_Ioi
  have hB : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => (t/l)^96*(l^4:ℝ)/l :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => by have := ht.trans hl; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hj hB,
    ← setIntegral_congr_fun measurableSet_Ioi he,hi.2]
  have hh : t^96*t^(4-96:ℝ) = t^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht]
    norm_num
  rw [hh]
  norm_num

set_option maxHeartbeats 1050000 in
/-- The auxiliary part of the early gradient budget over the original
central band. The quartic correction gives the exact outer power (t^3). -/
theorem actual_auxiliary_band_moment {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t L : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ ε^2/32) (hLU : L ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let H := fun l => stressHeatApply τ (auxiliaryQuartic C l p (G l)) l
    let D := (24*C₀*Real.exp 1935000)*C*(M^2*K)*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioc t L, (t/l)^96*H l x/l)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in Ioc t L, (t/l)^96*H l x/l) ∂σ) ≤
      ENNReal.ofReal ((D/92)*t^3) := by
  let τ := weighted ρ
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let C := auxiliaryCorrectionCoeff ε
  let f := |weightedH2Value p q|
  let θ := ε^2
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let H := fun l => stressHeatApply τ (R l) l
  let D := (24*C₀*Real.exp 1935000)*C*(M^2*K)*s
  let P := fun l => (t/l)^96/l
  let J := Ioc t L
  let S := sphere (0:Amb n) (Real.sqrt n)
  let A₀ := fun l x => P l*H l x
  have hAlt (l : ℝ) (x : Amb n) : (t/l)^96*H l x/l = A₀ l x := by unfold A₀ P; ring
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, (t/l)^96*H l x/l)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, (t/l)^96*H l x/l) ∂σ) ≤ ENNReal.ofReal ((D/92)*t^3)
  simp_rw [hAlt]
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, A₀ l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, A₀ l x) ∂σ) ≤ ENNReal.ofReal ((D/92)*t^3)
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  have hσ : ∀ᵐ x ∂σ, x ∈ S := (ae_restrict_of_ae (obstacleMeasure_support p pair u b)).mono
    fun x hx => by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hP : ContinuousOn P (Icc t L) := by
    have h : ContinuousOn (fun l : ℝ => t/l) (Icc t L) := continuousOn_const.div continuousOn_id
      (fun l hl => (ht.trans_le hl.1).ne')
    exact (h.pow 96).div continuousOn_id (fun l hl => (ht.trans_le hl.1).ne')
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  let F := auxiliaryQuarticLp hn p pair (pow_pos hε 2) hf hfM C
  have hF : ContinuousOn F (Icc t L) := by
    intro l hl
    obtain ⟨a,ha,_⟩ := auxiliaryQuarticLp_hasDerivAt hn p pair (pow_pos hε 2) hM hf hfM C
      (ht.trans_le hl.1) (by linarith only [hLU,hl.2,pow_pos hε 2])
    exact ha.continuousAt.continuousWithinAt
  have he (l : ℝ) : stressHeatApply τ (F l : Amb n → ℝ) l = H l := by
    funext x
    exact integral_congr_ae ((auxiliaryQuarticLp_ae hn p pair (pow_pos hε 2) hf hfM C l).mono
      fun y hy => congrArg (kernel n l x y * ·) hy)
  have hH := (moving_heat_spatial_jets hn pair ht hF).1
  change ContinuousOn (fun z : Amb n × ℝ => stressHeatApply τ (F z.2 : Amb n → ℝ) z.2 z.1)
    (univ ×ˢ Icc t L) at hH
  simp_rw [he] at hH
  have hcH : ContinuousOn (uncurry H) (Icc t L ×ˢ S) :=
    hH.comp continuous_swap.continuousOn (fun _ hz => ⟨mem_univ _,hz.1⟩)
  have hP' : ContinuousOn (fun r : ℝ × Amb n => P r.1) (Icc t L ×ˢ S) :=
    hP.comp continuousOn_fst (fun _ hr => hr.1)
  have hA : ContinuousOn (uncurry A₀) (Icc t L ×ˢ S) := hP'.mul hcH
  have hCpos : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hPos (l : ℝ) (hl : t ≤ l) : 0 ≤ P l := by have := ht.trans_le hl; unfold P; positivity
  have hN (l : ℝ) (hl : l ∈ J) (x : Amb n) (hx : x ∈ S) : 0 ≤ A₀ l x := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact mul_nonneg (hPos l hl.1.le)
      (stressHeatApply_nonneg hn (ht.trans hl.1) hx pair.2.2.1.2.1
        (ae_of_all _ fun y => mul_nonneg (mul_nonneg hCpos (pow_nonneg (ht.trans hl.1).le _))
          (obstacleWeight_nonneg _ _ _)))
  obtain ⟨P₀,hP₀,hX,_,hSwap⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) isClosed_sphere hσ hA hN
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    have : 0 ≤ K := (sq_nonneg _).trans hqK
    unfold D
    positivity
  have hPmeas : Measurable (fun l : ℝ => (t/l)^96*(l^4:ℝ)/l) := by fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [hSwap]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, A₀ l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (D/t*((t/l)^96*l^4/l)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with l hl
    have hl₀ := ht.trans hl.1
    have hrp : max 1 ((t/l)^(3/4:ℝ)) = 1 := max_eq_left (Real.rpow_le_one
      (div_nonneg ht.le hl₀.le) ((div_le_one hl₀).mpr hl.1.le) (by norm_num))
    have hh := actual_auxiliary_band_heat hn p pair hs hε hb hM u q hq hqK hq₀ hu hc hcc ht hl₀
      htU (hl.2.trans hLU) hsmall
    change (∫ x, H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*
      (C*l^4*M^2*K) at hh
    rw [hrp,mul_one] at hh
    have hh' : (∫ x, H l x ∂σ) ≤ (D/t)*l^4 := hh.trans_eq (by unfold D; ring)
    rw [show (∫ x, A₀ l x ∂σ) = P l*(∫ x, H l x ∂σ) from integral_const_mul _ _]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hh' (hPos l hl.1.le)).trans_eq
      (show P l*(D/t*l^4) = D/t*((t/l)^96*l^4/l) by unfold P; ring))
  refine hBound.trans ?_
  have hSub : J ⊆ Ioi t := fun _ hl => hl.1
  refine (lintegral_mono_set hSub).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  have hPM : Measurable (fun l : ℝ => ENNReal.ofReal ((t/l)^96*(l^4:ℝ)/l)) :=
    ENNReal.measurable_ofReal.comp hPmeas
  rw [lintegral_const_mul _ hPM,aux_mellin ht,
    ← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp

end YauGap.Moving
