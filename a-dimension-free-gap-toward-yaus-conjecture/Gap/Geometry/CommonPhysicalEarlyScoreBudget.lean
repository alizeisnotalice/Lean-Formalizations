module

public import Gap.Geometry.CommonPhysicalNormalScore
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Moving.ActualActiveScoreBudget
public import Gap.Moving.ActualScoreAngleBudget

/-! # The common moving source has the true early normal-score budget -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1450000 in
theorem actual_common_central_early_score_budget (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L C : ℝ} (ht : 0 < t) (hC : 0 < C) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ S.U) (hCut : 4*cutoffTime t ≤ S.U) (htSmall : C*(2^52 : ℝ)*t^48 ≤ 1)
    (hSmall : C*(2^196 : ℝ)*t^36 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : S.scale t x ≤ C*s) :
    let N l := ∫ y,normalHeatScore A l x y*(S.weight y+S.correction l y) ∂weighted ρ
    (∫⁻ l in Ioc t L,ENNReal.ofReal (movingHeatTimeDensity t l*(l^2*N l))) ≤
      ENNReal.ofReal (t*deriv (fun r => S.scale r x) t-(49/100 : ℝ)*S.scale t x) := by
  intro N
  let v l := S.scale l x
  let m l := saturatedScale s S.U heatCutoff S.density l x
  let w l := l*S.density l x
  let κ := (49/100 : ℝ)
  let E l := (l*deriv w l-κ*w l)/l^97
  obtain ⟨hm,hPos,_,_⟩ := S.density_measurable_bounded hs hx
  have hLU : 2*L ≤ S.U := by linarith only [hCut,hL]
  have hL₀ := ht.trans_le htL
  have hLLU : L < S.U := by linarith only [hL₀,hLU]
  have hlin := actual_common_central_early_linear S hs ht hC htU hCut htSmall hSmall hx hv
  have hLin (l : ℝ) (hl : l ∈ Icc t L) : m l = w l :=
    (hlin l ⟨ht.trans_le hl.1,hl.2.trans hL⟩).2
  have hSmallL := (hlin L ⟨hL₀,hL⟩).1
  have hT := S.temporal hs hx hL₀ hLU
  have hLog := (hT.2.2 hSmallL).1
  have hVd (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt v (96*(v l-m l)/l) l :=
    S.scale_hasDerivAt hs hx (ht.trans_le hl.1) (hl.2.trans_lt hLLU)
  have hTail : 0 ≤ (96-κ)*v L-96*m L := by
    change κ ≤ L*deriv (fun l => Real.log (v l)) L at hLog
    rw [((hVd L (right_mem_Icc.mpr htL)).log hT.1.ne').deriv] at hLog
    have h := (le_div_iff₀ hT.1).1 (show κ ≤ (L*(96*(v L-m L)/L))/v L by
      convert hLog using 1
      ring)
    have he : L*(96*(v L-m L)/L) = 96*(v L-m L) := by field_simp [hL₀.ne']
    rw [he] at h
    linarith only [h]
  have hMi : IntegrableOn (fun l => m l/l^97) (Ioi t) := saturatedScale_integrable hs hPos hm ht
  have hN (l : ℝ) (hl : l ∈ Icc t L) :
      DifferentiableAt ℝ w l ∧ 0 ≤ N l ∧ l^2*N l ≤ l*deriv w l-κ*w l := by
    obtain ⟨hW,_,hS,hB⟩ := actual_common_weight_normal_score S hs (ht.trans_le hl.1) (hl.2.trans_lt hLLU) hx
    have hNonneg : 0 ≤ w l := mul_nonneg (ht.trans_le hl.1).le (hPos l (ht.trans_le hl.1))
    refine ⟨hW,integral_nonneg_of_ae hS,hB.trans ?_⟩
    have h := mul_le_mul_of_nonneg_right (by norm_num : κ ≤ (199/400 : ℝ)) hNonneg
    linarith only [h]
  have hE (l : ℝ) (hl : l ∈ Icc t L) : 0 ≤ l*deriv w l-κ*w l :=
    (mul_nonneg (sq_nonneg l) (hN l hl).2.1).trans (hN l hl).2.2
  have hsplit := active_scale_score_split (κ := κ) ht htL hMi hLin
    (fun l hl => (hN l hl).1.hasDerivAt) hE
  change IntervalIntegrable E volume t L ∧
    (96-κ)*v t-96*m t = 96*t^96*(∫ l in t..L,E l)+(t/L)^96*((96-κ)*v L-96*m L) at hsplit
  have hPosA : ∀ᵐ l ∂volume.restrict (Ioc t L), 0 ≤ (96*t^96)*E l :=
    (ae_restrict_mem measurableSet_Ioc).mono fun l hl =>
      mul_nonneg (by positivity) (div_nonneg (hE l ⟨hl.1.le,hl.2⟩) (pow_nonneg (ht.trans hl.1).le _))
  have hBudget : (96*t^96)*(∫ l in t..L,E l) ≤ t*deriv v t-κ*v t := by
    rw [(hVd t (left_mem_Icc.mpr htL)).deriv]
    have hG : 0 ≤ (t/L)^96*((96-κ)*v L-96*m L) := by positivity
    have he : t*(96*(v t-m t)/t) = 96*(v t-m t) := by field_simp [ht.ne']
    rw [he]
    calc
      _ ≤ _ + (t/L)^96*((96-κ)*v L-96*m L) := le_add_of_nonneg_right hG
      _ = (96-κ)*v t-96*m t := hsplit.2.symm
      _ = _ := by ring
  change (∫⁻ l in Ioc t L,ENNReal.ofReal (movingHeatTimeDensity t l*(l^2*N l))) ≤ _
  calc
    _ ≤ ∫⁻ l in Ioc t L,ENNReal.ofReal ((96*t^96)*E l) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t L) measurableSet_Ioc] with l hl
      apply ENNReal.ofReal_le_ofReal
      have he : movingHeatTimeDensity t l*(l^2*N l) = (96*t^96)*(l^2*N l/l^97) := by
        unfold movingHeatTimeDensity
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN l ⟨hl.1.le,hl.2⟩).2.2
        (pow_nonneg (ht.trans hl.1).le _)) (by positivity)
    _ = ENNReal.ofReal ((96*t^96)*(∫ l in t..L,E l)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hsplit.1.1.const_mul _) hPosA,integral_const_mul,
        intervalIntegral.integral_of_le htL]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hBudget

end YauGap.Geometry
