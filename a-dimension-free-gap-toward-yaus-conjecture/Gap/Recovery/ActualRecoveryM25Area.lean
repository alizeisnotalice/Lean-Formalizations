module

public import Gap.Recovery.ActualRecoveryRetainedJets
public import Gap.Recovery.ActualRecoveryOccupation
public import Gap.Endpoint.CommonBandMassBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff Topology
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The actual M:25 area cost follows from the single physical common band
budget, without replacing the moving scale or its law. -/
theorem actual_recovery_area_budget (Q : ℕ → CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) (hT : 0<T) (hT₁ : T≤1) (I : Finset ℕ)
    (m : ℕ → ℝ≥0∞) (β : ℕ → ℝ → Amb n → ℝ)
    (hβ : ∀ i,Measurable (Function.uncurry (β i)))
    (hTU : ∀ i∈I,2*T≤(Q i).U)
    (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
    (hB : ∀ i∈I,∀ t x,‖x‖=Real.sqrt n → 0<β i t x →
      x∈centralBand (1/8) 16 s (Q i).scale t) :
    recoveryBracket I m T (fun i t => ENNReal.ofReal (s/t)*(round n) {x | 0<β i t x}) ≤
      ∑ i∈I,m i*ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget) := by
  unfold recoveryBracket
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (lintegral_mono fun t => mul_le_mul' le_rfl ?_).trans
    ((Q i).band_round_volume_budget hs (by norm_num : (0:ℝ)<1/8) (by norm_num : (1:ℝ)/8≤16)
      hT hT₁ (hTU i hi) (hTail i hi))
  apply measure_mono_ae
  filter_upwards [round_support n] with x hx hxβ
  exact hB i hi t x hx hxβ

set_option maxHeartbeats 1200000 in
theorem actual_recovery_row_stationary (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) (hTU : 2*T≤Q.U) (E : Amb n → ℝ≥0∞) (hE : Measurable E) :
    (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s Q.scale t,E x ∂round n ∂logTime T) ≤
      ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)*∫⁻ x,E x ∂round n := by
  let B := {z : ℝ×Amb n | z.2∈centralBand (1/8) 16 s Q.scale z.1}
  let _ : SigmaFinite (logTime T) := by unfold logTime; infer_instance
  have hB : MeasurableSet B := measurableSet_Icc.preimage (Q.scale_joint_measurable hs.le)
  let F (t : ℝ) (x : Amb n) := B.indicator (fun z=>E z.2) (t,x)
  have hF : Measurable (Function.uncurry F) := (hE.comp measurable_snd).indicator hB
  have hEq (t : ℝ) : (∫⁻x in centralBand (1/8) 16 s Q.scale t,E x ∂round n)=
    ∫⁻ x,F t x ∂round n := by
    have hSlice := Transport.band_measurable Q hs.le (1/8) 16 t
    rw [← lintegral_indicator hSlice]
    rfl
  simp only [hEq]
  rw [lintegral_lintegral_swap hF.aemeasurable,← lintegral_const_mul _ hE]
  apply lintegral_mono_ae
  filter_upwards [round_support n] with x hx
  have hSlice : MeasurableSet {t | (t,x)∈B} := hB.preimage (measurable_id.prodMk measurable_const)
  have hEq' : (fun t => F t x) = {t | (t,x)∈B}.indicator (fun _=>E x) := by
    funext t
    rfl
  rw [hEq',lintegral_indicator_const hSlice]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ bot_le
  have h := recovery_common_band_occupation Q hs (c:=1/8) (C:=16)
    (by norm_num) (by norm_num) hTU hx
  exact h.trans_eq (by congr 1 <;> ring_nf)

/-- Literal normalized moving-scale gradient in the central band has its
pointwise squared bound at every active positive time. -/
theorem actual_recovery_moving_gradient_point (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0<s) {t : ℝ} (ht : 0<t) (htU : t≤Q.U) {x : Amb n} (hx : ‖x‖=Real.sqrt n)
    (hB : x∈centralBand (1/8) 16 s Q.scale t) :
    s*‖s⁻¹ • gradS (Q.scale t) x‖^2≤(4608*16^2:ℝ)*(s/t) := by
  have hUpper : Q.scale t x≤16*s := hB.2
  have hLower : 0≤Q.scale t x := (mul_nonneg (by norm_num) hs.le).trans hB.1
  have h := (Q.spatial hs ht htU hx).1
  have hSq := pow_le_pow_left₀ hLower hUpper 2
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),mul_pow]
  have h1 : ‖gradS (Q.scale t) x‖^2≤4608*(16*s)^2/t :=
    (le_div_iff₀ ht).mpr (by calc
      ‖gradS (Q.scale t) x‖^2*t = t*‖gradS (Q.scale t) x‖^2 := mul_comm _ _
      _ ≤ 4608*(Q.scale t x)^2 := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg s⁻¹)) hs.le).trans_eq ?_
  field_simp [hs.ne',ht.ne'] <;> ring

end YauGap.Recovery
