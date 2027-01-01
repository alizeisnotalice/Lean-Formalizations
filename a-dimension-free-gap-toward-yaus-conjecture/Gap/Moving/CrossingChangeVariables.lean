module

public import Gap.Moving.ActualCrossingMeasurable
public import Gap.Moving.CrossingJets
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology ENNReal InnerProductSpace ContDiff

namespace YauGap.Moving

def crossingLogEnergy {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ)
    (t : ℝ) (x : Amb n) : ℝ :=
  let g := movingScaleSpaceJet v (t,x)
  ⟪A x g,g⟫_ℝ/(4*(t*movingScaleTimeJet v (t,x))^2)

def movingScaleEnergy {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ)
    (t : ℝ) (x : Amb n) : ℝ :=
  let g := movingScaleSpaceJet v (t,x)
  ⟪A x g,g⟫_ℝ

def centralCrossingCost {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ)
    (c : ℝ × Amb n → ℝ) (r : ℝ × Amb n) : ℝ≥0∞ :=
  if 0 < c r then ENNReal.ofReal (crossingLogEnergy A v (c r) r.2) else 0

theorem centralCrossingCost_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hA : ContDiff ℝ ∞ A)
    (v : ℝ → Amb n → ℝ) {c : ℝ × Amb n → ℝ} (hc : Measurable c) :
    Measurable (centralCrossingCost A v c) := by
  unfold centralCrossingCost crossingLogEnergy
  have hg := (movingScaleSpaceJet_measurable v).comp (hc.prodMk measurable_snd)
  have hd := (movingScaleTimeJet_measurable v).comp (hc.prodMk measurable_snd)
  have hM : Measurable (fun r : ℝ × Amb n => A r.2 (movingScaleSpaceJet v (c r,r.2))) :=
    (show Continuous (fun z : End n × Amb n => z.1 z.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hA.continuous.measurable.comp measurable_snd).prodMk hg)
  exact ((ENNReal.measurable_ofReal.comp ((hM.inner (𝕜 := ℝ) hg).div
    (measurable_const.mul ((hc.mul hd).pow_const 2)))).ite (measurableSet_lt measurable_const hc)) measurable_const

set_option maxHeartbeats 900000 in
/-- Coarea in the actual logarithmic-time variable, for one spatial point.
The proof retains the exact crossing derivative and its true Jacobian. -/
theorem actual_crossing_log_time_change_variables {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) (hSmall : 2*(2^52 : ℝ)*T^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hA : Admissible x (A x))
    (c : ℝ × Amb n → ℝ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    (∀ α, 0 < c (α,x) → c (α,x) ∈ Ioc 0 T ∧ v (c (α,x)) x = α*s) →
    (∀ α ∈ Icc (1:ℝ) 2, ∀ t ∈ Ioc 0 T, v t x = α*s → c (α,x) = t) →
    let J := {w ∈ Iic (Real.log T) | v (Real.exp w) x/s ∈ Icc (1:ℝ) 2}
    (∫⁻ α in Icc (1:ℝ) 2, centralCrossingCost A v c (α,x)) ≤
      ENNReal.ofReal ((s^2)⁻¹) * ∫⁻ w in J, ENNReal.ofReal (movingScaleEnergy A v (Real.exp w) x) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let I := Iic (Real.log T)
  let f := fun w => v (Real.exp w) x/s
  let d := fun w => Real.exp w*deriv (fun t => v t x) (Real.exp w)/s
  let J := I ∩ f ⁻¹' Icc (1:ℝ) 2
  let g := fun α => centralCrossingCost A v c (α,x)
  change (∀ α, 0 < c (α,x) → c (α,x) ∈ Ioc 0 T ∧ v (c (α,x)) x = α*s) →
    (∀ α ∈ Icc (1:ℝ) 2, ∀ t ∈ Ioc 0 T, v t x = α*s → c (α,x) = t) →
    (∫⁻ α in Icc (1:ℝ) 2, g α) ≤ _
  intro hc₁ hc₂
  have hTime (w : ℝ) (hw : w ∈ I) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp hw⟩
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) : t < ε^2/32 := by have := ht.1; have := ht.2; linarith
  have hD (t : ℝ) (ht : t ∈ Ioc 0 T) :
      HasDerivAt (fun l => v l x) (deriv (fun l => v l x) t) t :=
    (actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht.1 (hU t ht) hx).differentiableAt.hasDerivAt
  have hfd (w : ℝ) (hw : w ∈ I) : HasDerivAt f (d w) w := by
    have h := ((hD (Real.exp w) (hTime w hw)).comp w (Real.hasDerivAt_exp w)).div_const s
    simpa only [f,d,Function.comp_apply,mul_comm] using h
  have hJ : MeasurableSet J := by
    have hC : ContinuousOn f I := fun w hw => (hfd w hw).continuousAt.continuousWithinAt
    have hM' := hC.measurable_piecewise (continuous_const (y := (0:ℝ))).continuousOn measurableSet_Iic
    have hEq : J = I ∩ (I.piecewise f (fun _ => 0)) ⁻¹' Icc (1:ℝ) 2 := by
      ext z
      by_cases hz : z ∈ I <;> simp [J,hz]
    rw [hEq]
    exact measurableSet_Iic.inter (hM' measurableSet_Icc)
  have hSat (t : ℝ) (ht : t ∈ Ioc 0 T) (h₀ : v t x/s ≤ 2) :
      v t x ≤ scaleCeiling s t/(2^52:ℝ) := by
    have hPow := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (by positivity : 0 ≤ 2*(2^52:ℝ))).trans hSmall
    have hV := (div_le_iff₀ hs).mp h₀
    rw [scaleCeiling]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).mpr
    apply (le_div_iff₀ (pow_pos ht.1 48)).mpr
    calc
      v t x*2^52*t^48 ≤ (2*s)*2^52*t^48 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (by norm_num)) (pow_nonneg ht.1.le _)
      _ = s*(2*2^52*t^48) := by ring
      _ ≤ s := mul_le_of_le_one_right hs.le hPow
  have hSlope (t : ℝ) (ht : t ∈ Ioc 0 T) (ha : v t x ≤ scaleCeiling s t/(2^52:ℝ)) :
      v t x/4 ≤ t*deriv (fun l => v l x) t := by
    have hTU' : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hV := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1 hTU' hx
    have hL := (hV.2.2 ha).1
    change (1/4:ℝ) ≤ t*deriv (fun l => Real.log (v l x)) t at hL
    rw [((hD t ht).log hV.1.ne').deriv,← mul_div_assoc] at hL
    have hh := (le_div_iff₀ hV.1).mp hL
    change (1/4:ℝ)*v t x ≤ t*deriv (fun l => v l x) t at hh
    linarith only [hh]
  have hMono : MonotoneOn f J := by
    intro a ha z hz haz
    let t := Real.exp z
    let r := Real.exp a
    have ht := hTime z hz.1
    have hr := hTime a ha.1
    have htU' : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hrt : r ≤ t := Real.exp_monotone haz
    have hAct := (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu
      ht.1 htU' hx (hSat t ht hz.2.2)).1
    have hP := scale_power_upper (v := fun l => v l x) (a := (1/4:ℝ)) hr.1 hrt (fun l hl => by
      have hlt : l ∈ Ioc 0 t := ⟨hr.1.trans_le hl.1,hl.2⟩
      have hlT : l ∈ Ioc 0 T := ⟨hlt.1,hlt.2.trans ht.2⟩
      have hlU : 2*l ≤ ε^2/32 := (mul_le_mul_of_nonneg_left hlT.2 (by norm_num)).trans hTU
      have hV := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hlt.1 hlU hx
      exact ⟨hV.1,((hD l hlT).log hV.1.ne').differentiableAt,(hV.2.2 (hAct l hlt)).1⟩)
    have hp := Real.rpow_le_one (div_nonneg hr.1.le ht.1.le) ((div_le_one ht.1).mpr hrt)
      (by norm_num : (0:ℝ) ≤ 1/4)
    have hV := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1 htU' hx).1
    exact div_le_div_of_nonneg_right (hP.trans (mul_le_of_le_one_right hV.le hp)) hs.le
  have hfJ : f '' J ⊆ Icc (1:ℝ) 2 := by rintro _ ⟨w,hw,rfl⟩; exact hw.2
  have hset : MeasurableSet (f '' J) := hJ.image_of_monotoneOn hMono
  have hZero : ∀ α ∈ Icc (1:ℝ) 2, α ∉ f '' J → g α = 0 := by
    intro α ha hImage
    have hh : ¬ 0 < c (α,x) := by
      intro hp
      obtain ⟨ht,he⟩ := hc₁ α hp
      let w := Real.log (c (α,x))
      have hw : w ∈ I := Real.log_le_log ht.1 ht.2
      have hf : f w = α := by
        change v (Real.exp (Real.log (c (α,x)))) x/s = α
        rw [Real.exp_log ht.1,he,mul_div_cancel_right₀ _ hs.ne']
      exact hImage ⟨w,⟨hw,by change f w ∈ Icc (1:ℝ) 2; rwa [hf]⟩,hf⟩
    change (if 0 < c (α,x) then _ else 0) = 0
    rw [ite_eq_right hh]
  have hImage : (∫⁻ α in Icc (1:ℝ) 2, g α) = ∫⁻ α in f '' J, g α := by
    rw [← lintegral_indicator measurableSet_Icc,← lintegral_indicator hset]
    apply lintegral_congr
    intro α
    by_cases h : α ∈ f '' J
    · rw [indicator_of_mem h,indicator_of_mem (hfJ h)]
    · rw [indicator_of_notMem h]
      by_cases hα : α ∈ Icc (1:ℝ) 2
      · rw [indicator_of_mem hα,hZero α hα h]
      · rw [indicator_of_notMem hα]
  rw [hImage,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hJ
    (fun w hw => (hfd w hw.1).hasDerivWithinAt) hMono g]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) hJ] with w hw
  let t := Real.exp w
  let b' := t*deriv (fun l => v l x) t
  let E := movingScaleEnergy A v t x
  have ht := hTime w hw.1
  have hv : v t x/s ∈ Icc (1:ℝ) 2 := hw.2
  have hvc : s ≤ v t x := by have h := (le_div_iff₀ hs).mp hv.1; simpa only [one_mul] using h
  have hLower := hSlope t ht (hSat t ht hv.2)
  have hb' : 0 < b' := by unfold b'; linarith only [hs,hvc,hLower]
  have hE : 0 ≤ E := hA.2.2.1 _
  have hEq : c (f w,x) = t := hc₂ (f w) hv t ht (by change v t x = (v t x/s)*s; field_simp)
  have hJet := (actual_movingScale_joint_jets hn p pair (b := b) hs hε hM u q hq hu ht.1 (hU t ht) x).2
  have hg : g (f w) = ENNReal.ofReal (E/(4*b'^2)) := by
    unfold g centralCrossingCost
    rw [hEq,ite_eq_left ht.1]
    unfold crossingLogEnergy
    rw [hJet]
    rfl
  rw [hg]
  change ENNReal.ofReal (b'/s)*ENNReal.ofReal (E/(4*b'^2)) ≤ ENNReal.ofReal ((s^2)⁻¹)*ENNReal.ofReal E
  rw [← ENNReal.ofReal_mul (div_nonneg hb'.le hs.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hB : s ≤ 4*b' := by unfold b'; linarith only [hvc,hLower]
  have he₀ : (b'/s)*(E/(4*b'^2)) = E/(s*(4*b')) := by field_simp [hs.ne',hb'.ne']
  rw [he₀,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left hE (pow_pos hs 2)
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hB hs.le)

end YauGap.Moving
