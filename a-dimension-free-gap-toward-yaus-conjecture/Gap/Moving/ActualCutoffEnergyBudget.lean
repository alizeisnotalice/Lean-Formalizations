module

public import Gap.Moving.ActualCutoffEnergy
public import Gap.Moving.CompactHeatMoment
public import Gap.Moving.PositivePrimitiveSymmetric

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Selection

set_option maxHeartbeats 1200000 in
/-- The full absolute logarithmic-time budget (W:17), for the actual
moving cutoff and genuine scalar heat primitive. -/
theorem actual_cutoff_energy_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hCut : 2*cutoffTime T ≤ ε^2/32)
    (hN : (10^9 : ℝ)*9 ≤ -Real.log T) (hLog : Real.log C₀ ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) (f : ℝ → Lp ℝ 2 (weighted ρ)) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*C
    let D₀ := (68*(D:ℝ)/Real.log 2)*((145/2:ℝ)*(96/95:ℝ)*C+(384/191:ℝ)*Real.sqrt B)
    (∀ t ∈ Ioc 0 T,
      (0 ≤ᵐ[τ] (f t : Amb n → ℝ)) ∧ (∀ᵐ y ∂τ, f t y ≤ M^4) ∧
        (τ.withDensity fun y => ENNReal.ofReal (f t y)) ≤ σ t) →
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal
      |cutoffPrimitiveEnergy (A := A) p u b s (Real.exp w) (v (Real.exp w)) (f (Real.exp w))|) ≤
        ENNReal.ofReal ((((96/94:ℝ)*bandLogTimeConstant c₀ C₀*(8*Real.exp 2/ε)+D₀/3)*M^2)*s*K) := by
  let τ := weighted ρ
  let V := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := fun t => (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s V t)
  let L := obstacleStressExpression b p pair u
  let ν := τ.withDensity fun y => ENNReal.ofReal |L y|
  let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*C
  let D₀ := (68*(D:ℝ)/Real.log 2)*((145/2:ℝ)*(96/95:ℝ)*C+(384/191:ℝ)*Real.sqrt B)
  let U := D₀*s*M^2*K
  let W := Iic (Real.log T)
  let F := fun w => ∫⁻ y, positiveStressPrimitive (σ (Real.exp w)) (Real.exp w) y ∂ν
  let E := fun w => ENNReal.ofReal (U*(Real.exp w)^3)
  dsimp only []
  intro hf
  change (∫⁻ w in W, ENNReal.ofReal
    |cutoffPrimitiveEnergy (A := A) p u b s (Real.exp w) (V (Real.exp w)) (f (Real.exp w))|) ≤
      ENNReal.ofReal ((((96/94:ℝ)*bandLogTimeConstant c₀ C₀*(8*Real.exp 2/ε)+D₀/3)*M^2)*s*K)
  have hC₀ := hc.trans_le hcc
  have hK := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hC : 0 ≤ C := by unfold C bandHeatConstant; positivity
  have hD₀ : 0 ≤ D₀ := by
    unfold D₀
    exact mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (by positivity)
  have hU : 0 ≤ U := by unfold U; positivity
  have hPt : ∀ᵐ w ∂volume.restrict W,
      ENNReal.ofReal |cutoffPrimitiveEnergy (A := A) p u b s (Real.exp w)
        (V (Real.exp w)) (f (Real.exp w))| ≤ F w+E w := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := W) measurableSet_Iic] with w hw
    let t := Real.exp w
    have ht : 0 < t := Real.exp_pos _
    have htT : t ≤ T := (Real.le_log_iff_exp_le hT).mp hw
    have htU : 2*t ≤ ε^2/32 := by linarith only [hTU,htT]
    have hCut' : 2*cutoffTime t ≤ ε^2/32 := by
      have h := Real.rpow_le_rpow ht.le htT (by norm_num : 0 ≤ (11/12:ℝ))
      change cutoffTime t ≤ cutoffTime T at h
      linarith only [h,hCut]
    have hs' : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 48) (by positivity)).trans hsmall
    have hlog' : Real.log t ≤ Real.log T := Real.log_le_log ht htT
    have hN' : (10^9:ℝ)*9 ≤ -Real.log t := by linarith only [hN,hlog']
    have hLog' : Real.log C₀ ≤ 3*(-Real.log t) := by linarith only [hLog,hlog']
    have ht' : t ∈ Ioc 0 T := ⟨ht,htT⟩
    have h := actual_cutoff_energy_bound hn p pair hs hε hb hM u q hq hqK hq₀ hu hE
      hc hcc ht (htT.trans hT₁) htU hs' hCut' hN' hLog' hD (hf t ht').1 (hf t ht').2.1 (hf t ht').2.2
    exact h
  refine (lintegral_mono_ae hPt).trans ?_
  have hm : Measurable E := by
    unfold E
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.pow_const 3))
  rw [lintegral_add_right F hm]
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hLi := obstacleStressExpression_integrable p pair u b M huM
  have hMass : ν univ = ENNReal.ofReal (∫ y, |L y| ∂τ) := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa only [Real.norm_eq_abs] using hLi.norm)
        (ae_of_all _ fun _ => abs_nonneg _)]
  let : IsFiniteMeasure ν := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hPair := actual_moving_primitive_pair_budget hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc hT hTU hsmall hν
  have hGeom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (obstacleMeasure τ b (weightedH2Value p u)) := isFiniteMeasure_of_le _ hGeom
  have hFPair : (∫⁻ w in W, F w) ≤ ENNReal.ofReal ((96/94:ℝ)*bandLogTimeConstant c₀ C₀*s)*ν univ := by
    refine le_trans (le_of_eq ?_) hPair
    apply lintegral_congr
    intro w
    let : IsFiniteMeasure (σ (Real.exp w)) := by dsimp only [σ]; infer_instance
    exact positiveStressPrimitive_pair_symm hn (Real.exp_pos w)
  have hBnd : ν univ ≤ ENNReal.ofReal ((8*Real.exp 2/ε)*M^2*K) := by
    rw [hMass]
    exact ENNReal.ofReal_le_ofReal (actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE).2.2.2
  let C₁ := (96/94:ℝ)*bandLogTimeConstant c₀ C₀*s
  let C₂ := (8*Real.exp 2/ε)*M^2*K
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hFdom : (∫⁻ w in W, F w) ≤ ENNReal.ofReal (C₁*C₂) := by
    refine hFPair.trans ((mul_le_mul_right hBnd _).trans_eq ?_)
    rw [← mul_comm (ENNReal.ofReal C₂),← ENNReal.ofReal_mul hC₂,mul_comm]
  have hEdom : (∫⁻ w in W, E w) ≤ ENNReal.ofReal (U/3) := by
    have he : (∫⁻ w in W, ENNReal.ofReal ((Real.exp w)^3)) = ENNReal.ofReal (T^3/3) := by
      have h := log_time_power_lintegral (a := 3) (by norm_num) hT
      rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
      simp_rw [Real.rpow_natCast] at h
      exact h
    unfold E
    simp_rw [ENNReal.ofReal_mul hU]
    have hm : Measurable (fun w => ENNReal.ofReal ((Real.exp w)^3)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const 3)
    rw [lintegral_const_mul _ hm,he,← ENNReal.ofReal_mul hU]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num : (0:ℝ)≤3)) hU).trans_eq (by ring))
  refine (add_le_add hFdom hEdom).trans_eq ?_
  have hLog₀ : 0 ≤ bandLogTimeConstant c₀ C₀ := by
    have hlog' : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hDen : 0 < 1-Real.exp (-bandHeatExponent/2) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by unfold bandHeatExponent; norm_num))
    have hQ : 0 ≤ bandOccupationConstant c₀ C₀ := by
      dsimp only [bandOccupationConstant]
      exact div_nonneg (by unfold bandHeatExponent; positivity) hDen.le
    dsimp only [bandLogTimeConstant,bandHeatConstant]
    positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ hC₂) (div_nonneg hU (by norm_num))]
  congr 1
  unfold C₁ C₂ U
  ring

end YauGap.Moving
