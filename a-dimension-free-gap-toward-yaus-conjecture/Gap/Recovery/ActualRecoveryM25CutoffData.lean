module

public import Gap.Recovery.ActualRecoveryM25WindowAssembly
public import Gap.Recovery.ActualRecoveryList
public import Gap.Core.Transport.SobolevSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

theorem recovery_psi_M25_support {K : ℝ} (hK : 0<K) {z : Fin 5 → ℝ}
    (h : (recoveryPsiWindow K).value z ≠ 0) :
    z 0 ∈ Icc (1/4:ℝ) 6 ∧ z 4 ∈ Icc (1/8:ℝ) 16 := by
  have ho := RecoveryWindow.value_support (recovery_windows_valid hK).1 h
  obtain ⟨h0,_,_,_,h4⟩ := ho
  change z 0 ∈ Ioo (5/8:ℝ) (5/2) at h0
  change z 4 ∈ Ioo (3/8:ℝ) 6 at h4
  exact ⟨⟨by linarith only [h0.1],by linarith only [h0.2]⟩,
    ⟨by linarith only [h4.1],by linarith only [h4.2]⟩⟩

theorem recovery_beta_M25_support {K : ℝ} (hK : 0<K) {z : Fin 5 → ℝ}
    (h : (recoveryBetaWindow K).value z ≠ 0) :
    z 0 ∈ Icc (1/4:ℝ) 6 ∧ z 4 ∈ Icc (1/8:ℝ) 16 := by
  obtain ⟨h0,_,_,_,h4⟩ := RecoveryWindow.value_support (recovery_windows_valid hK).2.1 h
  change z 0 ∈ Ioo (9/16:ℝ) (11/4) at h0
  change z 4 ∈ Ioo (1/4:ℝ) 10 at h4
  exact ⟨⟨by linarith only [h0.1],by linarith only [h0.2]⟩,
    ⟨by linarith only [h4.1],by linarith only [h4.2]⟩⟩

/-- Zero extension off the finite physical index list and the original
active log-time interval. This does not change the recovery law. -/
def recoveryPhysicalGate {E : Type*} [Zero E] (I : Finset ℕ) (T : ℝ)
    (u : ℕ → ℝ → Amb n → E) (i : ℕ) (t : ℝ) (x : Amb n) : E :=
  if i∈I ∧ t∈Ioc 0 T then u i t x else 0

theorem recoveryPhysicalGate_measurable {E : Type*} [MeasurableSpace E] [Zero E]
    (I : Finset ℕ) (T : ℝ) (u : ℕ → ℝ → Amb n → E)
    (hm : ∀ i∈I,Measurable (Function.uncurry (u i))) (i : ℕ) :
    Measurable (Function.uncurry (recoveryPhysicalGate I T u i)) := by
  by_cases hi : i∈I
  · change Measurable (fun z : ℝ×Amb n => if i∈I ∧ z.1∈Ioc 0 T then u i z.1 z.2 else 0)
    simp only [hi,true_and]
    exact Measurable.piecewise (measurableSet_Ioc.preimage measurable_fst) (hm i hi) measurable_const
  · change Measurable (fun z : ℝ×Amb n => if i∈I ∧ z.1∈Ioc 0 T then u i z.1 z.2 else 0)
    simp only [hi,false_and,ite_false]
    exact measurable_const

theorem recoveryPhysicalGate_jet (I : Finset ℕ) (T : ℝ)
    (u : ℕ → ℝ → Amb n → ℝ) (v : ℕ → ℝ → Amb n → Amb n)
    (h : ∀ i∈I,∀ t∈Ioc 0 T,VolumeHOne (u i t) (v i t)) :
    ∀ i t,VolumeHOne (recoveryPhysicalGate I T u i t) (recoveryPhysicalGate I T v i t) := by
  intro i t
  by_cases hi : i∈I ∧ t∈Ioc 0 T
  · have hu : recoveryPhysicalGate I T u i t = u i t := funext fun x => ite_eq_left hi
    have hv : recoveryPhysicalGate I T v i t = v i t := funext fun x => ite_eq_left hi
    rw [hu,hv]
    exact h i hi.1 t hi.2
  · have hu : recoveryPhysicalGate I T u i t = 0 := funext fun x => ite_eq_right hi
    have hv : recoveryPhysicalGate I T v i t = 0 := funext fun x => ite_eq_right hi
    rw [hu,hv]
    exact Transport.hOne_zero n

theorem recovery_weakDetectorGradient_lintegral (R : RecoveryGradientList n ℕ)
    (u : ℕ→ℝ→Amb n→ℝ) (d : ℕ→ℝ→Amb n→Amb n)
    (hJ : ∀ i t,VolumeHOne (u i t) (d i t)) (i : ℕ) (t r : ℝ) :
    ENNReal.ofReal (R.weakDetectorGradient d (i,t,r,())) =
      ∫⁻ x,ENNReal.ofReal (R.s*‖d i t x‖^2) ∂round n := by
  unfold RecoveryGradientList.weakDetectorGradient
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal]
  · exact ((hJ i t).2.1.integrable_norm_pow (p:=2) (by norm_num)).const_mul R.s
  · exact ae_of_all _ fun _ => mul_nonneg R.scale_pos.le (sq_nonneg _)

theorem recovery_detectorArea_lintegral (R : RecoveryGradientList n ℕ)
    (β : ℕ→ℝ→Amb n→ℝ) (i : ℕ) (t r : ℝ) :
    ENNReal.ofReal (R.detectorArea β (i,t,r,())) =
      ENNReal.ofReal (R.s/t)*(round n) {x | 0<β i t x} := by
  unfold RecoveryGradientList.detectorArea
  rw [ENNReal.ofReal_mul (le_max_left _ _),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases h : 0≤R.s/t
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

theorem recovery_localizedGradient_lintegral (R : RecoveryGradientList n ℕ)
    (β : ℕ→ℝ→Amb n→ℝ) (i : ℕ) (t : ℝ) :
    ENNReal.ofReal (R.localizedGradientCost β i t) =
      ∫⁻ x in {x | 0<β i t x},ENNReal.ofReal (R.s*‖gradS (R.f i) x‖^2) ∂round n := by
  unfold RecoveryGradientList.localizedGradientCost
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal]
  · exact ((round_integrable_of_continuous ((contDiff_gradS (R.f_smooth i)).continuous.norm.pow 2)).const_mul R.s).integrableOn
  · exact ae_of_all _ fun _ => mul_nonneg R.scale_pos.le (sq_nonneg _)

set_option maxHeartbeats 2500000 in
/-- A complete actual weak M:25 cutoff receiver on the genuine retained
context, with dimension-free coefficients selected before the input.
The upper bounds are the physical costs of the already selected common
graph and moving bands, not a conditional second geometry construction. -/
theorem actual_recovery_M25_cutoff_data {K : ℝ} (hK : 0<K) :
    ∃ Dψ > 0, ∃ Dβ > 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} (hs : 0<s) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {L : NNReal}
      (O : CommonOrderObstacleFamily hn p pair hs ha L) {j : ℕ} (hj : 0<j)
      (I : Finset ℕ) (hI : ∀ i∈I, i<O.N j)
      (M : RoundDomain n) (Q : ℕ → CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
      {T : ℝ} (hT : 0<T) (hT₁ : T≤1) (hTU : ∀ i∈I,2*T≤(Q i).U)
      (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
      (hL : LipschitzWith L dyadicAmplitudeCutoff)
      (b : Amb n→ℝ) (hb : ContDiff ℝ ∞ b)
      (hCharge : ∀ x,‖x‖=Real.sqrt n → ρ x*b x = -s*lapS a x),
      let ctx i := O.retainedContext j i (weightedH2Value p M) (Q i)
      let R := actualRecoveryList pair hs a b ha hb hCharge I T K ctx
        (fun i => O.retainedContext_measurable j i (weightedH2Value p M) (Q i))
      let ψ := recoveryPhysicalGate I T (fun i t x => (recoveryPsiWindow K).value (ctx i t x))
      let β := recoveryPhysicalGate I T (fun i t x => (recoveryBetaWindow K).value (ctx i t x))
      let g := R.localRecoveryCharge (fun i t x => (recoveryEtaWindow K).value (ctx i t x))
      let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
      let B := ∑ i∈I,R.weight i*ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget)
      let A₀ := (5:ℝ≥0∞)*H*(∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)
      let J := A₀+H*ENNReal.ofReal (50*commonOrderCostBound L j)+
        H*ENNReal.ofReal (50*commonOrderCostBound L j)+
        (5:ℝ≥0∞)*H*(∫⁻ x,ENNReal.ofReal (s*‖roundH2Gradient M x‖^2) ∂round n)+
        ENNReal.ofReal (4608*16^2:ℝ)*B
      ∃ dψ dβ : ℕ→ℝ→Amb n→Amb n,
      (∀ i,Measurable (Function.uncurry (ψ i))) ∧ (∀ i,Measurable (Function.uncurry (β i))) ∧
      (∀ i,Measurable (Function.uncurry (dψ i))) ∧ (∀ i,Measurable (Function.uncurry (dβ i))) ∧
      (∀ i t,VolumeHOne (ψ i t) (dψ i t)) ∧ (∀ i t,VolumeHOne (β i t) (dβ i t)) ∧
      ∀ C : ℝ, B≤ENNReal.ofReal C → A₀≤ENNReal.ofReal C →
        ENNReal.ofReal Dψ*J≤ENNReal.ofReal C → ENNReal.ofReal Dβ*J≤ENNReal.ofReal C →
        R.WeakRecoveryCutoffData g ψ β dψ dβ C := by
  obtain ⟨Dψ,hDψ,hψ⟩ := actual_recovery_window_M25_gradient (recoveryPsiWindow K)
    (recovery_windows_valid hK).1 (fun _ => recovery_psi_M25_support hK)
  obtain ⟨Dβ,hDβ,hβ⟩ := actual_recovery_window_M25_gradient (recoveryBetaWindow K)
    (recovery_windows_valid hK).2.1 (fun _ => recovery_beta_M25_support hK)
  refine ⟨Dψ,hDψ,Dβ,hDβ,?_⟩
  intro n ρ A hn p pair s hs a ha L O j hj I hI M Q T hT hT₁ hTU hTail hNorm hL b hb hCharge
  intro ctx R ψ β g H B A₀ J
  let ψ₀ i t x := (recoveryPsiWindow K).value (ctx i t x)
  let β₀ i t x := (recoveryBetaWindow K).value (ctx i t x)
  let η i t x := (recoveryEtaWindow K).value (ctx i t x)
  have hctx (i : ℕ) : Measurable (Function.uncurry (ctx i)) :=
    O.retainedContext_measurable j i (weightedH2Value p M) (Q i)
  have hψ₀m (i : ℕ) : Measurable (Function.uncurry (ψ₀ i)) :=
    (recoveryPsiWindow K).value_smooth.continuous.measurable.comp (hctx i)
  have hβ₀m (i : ℕ) : Measurable (Function.uncurry (β₀ i)) :=
    (recoveryBetaWindow K).value_smooth.continuous.measurable.comp (hctx i)
  have hmψ (i : ℕ) : Measurable (Function.uncurry (ψ i)) :=
    recoveryPhysicalGate_measurable I T ψ₀ (fun i _ => hψ₀m i) i
  have hmβ (i : ℕ) : Measurable (Function.uncurry (β i)) :=
    recoveryPhysicalGate_measurable I T β₀ (fun i _ => hβ₀m i) i
  obtain ⟨dψ₀,hdψm,hJψ,hBψ⟩ := hψ hn p pair hs ha O hj I hI M Q hT hT₁ hTU hTail hNorm hL
  obtain ⟨dβ₀,hdβm,hJβ,hBβ⟩ := hβ hn p pair hs ha O hj I hI M Q hT hT₁ hTU hTail hNorm hL
  let dψ := recoveryPhysicalGate I T dψ₀
  let dβ := recoveryPhysicalGate I T dβ₀
  have hWψ : ∀ i t,VolumeHOne (ψ i t) (dψ i t) := recoveryPhysicalGate_jet I T ψ₀ dψ₀ hJψ
  have hWβ : ∀ i t,VolumeHOne (β i t) (dβ i t) := recoveryPhysicalGate_jet I T β₀ dβ₀ hJβ
  refine ⟨dψ,dβ,hmψ,hmβ,recoveryPhysicalGate_measurable I T dψ₀ hdψm,
    recoveryPhysicalGate_measurable I T dβ₀ hdβm,hWψ,hWβ,?_⟩
  intro C hCB hCA hCψ hCβ
  have hTime : ∀ᵐ t ∂logTime T,t∈Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hNest := actualRecoveryList_nested pair hs a b ha hb hCharge I T K ctx hctx hK (fun _ _ _=>rfl)
  have hSupp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (_hx : ‖x‖=Real.sqrt n)
      (hP : 0<β i t x) :
      a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t := by
    by_cases ht : t∈Ioc 0 T
    · have hp : (recoveryBetaWindow K).value (ctx i t x) ≠ 0 := by
        simpa only [β,recoveryPhysicalGate,ite_eq_left (And.intro hi ht)] using hP.ne'
      have h := recovery_beta_M25_support hK hp
      have h4 : (Q i).scale t x/s ∈ Icc (1/8:ℝ) 16 := h.2
      exact ⟨h.1,⟨(le_div_iff₀ hs).mp h4.1,(div_le_iff₀ hs).mp h4.2⟩⟩
    · simp only [β,recoveryPhysicalGate,hi,true_and,ite_eq_right ht,lt_self_iff_false] at hP
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t x hx
    by_cases h : i∈I ∧ t∈Ioc 0 T
    · simpa only [ψ,β,recoveryPhysicalGate,ite_eq_left h] using hNest.1 i t x
    · simp only [ψ,β,recoveryPhysicalGate,ite_eq_right h,le_refl,zero_le_one,and_self]
  · intro i t x hx hB
    by_cases h : i∈I ∧ t∈Ioc 0 T
    · simpa only [ψ,recoveryPhysicalGate,ite_eq_left h] using hNest.2.1 i t x
        (by simpa only [β,recoveryPhysicalGate,ite_eq_left h] using hB)
    · simp only [ψ,recoveryPhysicalGate,ite_eq_right h]
  · intro i hi
    filter_upwards [hTime] with t ht
    filter_upwards [hNest.2.2.1 i t] with x hx
    have hh : i∈I ∧ t∈Ioc 0 T := ⟨hi,ht⟩
    simpa only [ψ,recoveryPhysicalGate,ite_eq_left hh] using hx.1
  · intro i t x hx hP
    by_cases h : i∈I ∧ t∈Ioc 0 T
    · exact hNest.2.2.2.1 i t x (by simpa only [β,recoveryPhysicalGate,ite_eq_left h] using hP)
    · simp only [β,recoveryPhysicalGate,ite_eq_right h,lt_self_iff_false] at hP
  · simp only [recovery_detectorArea_lintegral]
    exact (actual_recovery_area_budget Q hs hT hT₁ I R.weight β hmβ hTU hTail
      (fun i hi t x hx hp => (hSupp i hi t x hx hp).2)).trans hCB
  · simp only [recovery_weakDetectorGradient_lintegral R ψ dψ hWψ]
    refine (recoveryBracket_mono_ae I R.weight T ?_).trans (hBψ.trans hCψ)
    intro i hi
    filter_upwards [hTime] with t ht
    simp only [dψ,recoveryPhysicalGate,ite_eq_left (And.intro hi ht)]
    exact le_rfl
  · simp only [recovery_weakDetectorGradient_lintegral R β dβ hWβ]
    refine (recoveryBracket_mono_ae I R.weight T ?_).trans (hBβ.trans hCβ)
    intro i hi
    filter_upwards [hTime] with t ht
    simp only [dβ,recoveryPhysicalGate,ite_eq_left (And.intro hi ht)]
    exact le_rfl
  · simp only [recovery_localizedGradient_lintegral]
    refine (recoveryBracket_mono_ae I R.weight T ?_).trans
      ((actual_recovery_M25_scaled_stationary Q hs I a β hmβ hTU hSupp
        (gradS a) (contDiff_gradS ha).continuous.measurable).trans hCA)
    intro i hi
    filter_upwards [] with t
    apply le_of_eq
    congr 1
    funext x
    rw [show R.f i=(amplitudeLevel i)⁻¹ • a from rfl,gradS_const_smul]
    rfl

end YauGap.Recovery
