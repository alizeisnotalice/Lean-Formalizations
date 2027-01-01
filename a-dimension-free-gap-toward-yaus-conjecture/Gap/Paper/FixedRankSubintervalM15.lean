module

public import Gap.Paper.FixedRankOperatorM15
public import Gap.Selection.WeakHeatDifference

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankPrimitive_value_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (htm : Measurable t) (ht : ∀ r, 0 < t r) (Y : (r : R) → fixedRankSobolevSpace n rank (t r))
    (hY : ∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (t r) W⟫_ℝ)) :
    @Measurable R (Lp (FixedRankValueJet n rank) 2 (round n)) _ (borel _)
      (fun r => (fixedRankDistributionPrimitive (rank:=rank) hn (ht r) (hL r) (Y r)).val) := by
  let A := fixedRankSobolevSpace n rank 1
  let H := Lp (FixedRankValueJet n rank) 2 (round n)
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : SecondCountableTopology H := roundLp_two_secondCountable n (FixedRankValueJet n rank)
  let U r := fixedRankDistributionPrimitive (rank:=rank) hn (ht r) (hL r) (Y r)
  let X r := fixedRankRescale n rank (ht r) (U r)
  have hX : Measurable X := fixedRankPrimitive_rescaled_borel hn hLm hL ht Y hY
  have hV : Measurable (fun r => (X r).val) := continuous_subtypeVal.measurable.comp hX
  have hInv : Measurable (fun r => Real.sqrt (t r)⁻¹) := Real.continuous_sqrt.measurable.comp htm.inv
  have hEq : (fun r => (U r).val) = fun r => scaleFirstSquare (Real.sqrt (t r)⁻¹) (X r).val :=
    funext (fun r => congrArg Subtype.val (fixedRankUnscale_rescale (ht r) (U r)).symm)
  exact hEq ▸ (scaleFirstSquare_measurable hInv hV)

theorem fixedRankDistributionPrimitive_zero (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (Y : fixedRankSobolevSpace n rank t) :
    fixedRankDistributionPrimitive (rank:=rank) hn ht (L := 0) le_rfl Y = 0 := by
  apply denseHilbert_dual_unique (fixedRankSobolevJet n rank t) (fixedRankSobolevJet_dense n rank t)
  intro F
  rw [fixedRankDistributionPrimitive_test]
  let W : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn 0 (fixedRankShiftLoad t F).val,
    fixedRankHeatPrimitiveSingle_contDiff hn le_rfl (smoothFixedRank (fixedRankShiftLoad t F))⟩
  have hW : W = 0 := by
    apply Subtype.ext
    funext x
    exact intervalIntegral.integral_same
  change ⟪Y,fixedRankSobolevJet n rank t W⟫_ℝ = _
  rw [hW,map_zero,inner_zero_right,inner_zero_left]

theorem fixedRankDistribution_nonneg_primitive_Borel_M15 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ l : ℝ → ℝ, Measurable l →
    ∀ hl : ∀ r, 0 ≤ l r, (∀ r, l r ≤ L r) →
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ)) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hl r) (Y r)
    ∃ J : fixedRankSobolevSpace n rank 1,
      Integrable (fun r => ‖U r‖^2) τ ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        Integrable (fun r => ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hM15⟩ := fixedRankDistribution_operators_Borel_M15 (rank:=rank) hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL l hlm hl hlL Y hSupp hBorel N hN hCost U
  let L' r := if 0 < l r then l r else L r
  let Y' (r : ℝ) : fixedRankSobolevSpace n rank (L r) := if 0 < l r then Y r else 0
  have hLm : Measurable L := measurable_const.mul Real.measurable_exp
  have hm : MeasurableSet {r | 0 < l r} := measurableSet_lt measurable_const hlm
  have hL'm : Measurable L' := hlm.ite hm hLm
  have hL' (r : ℝ) : 0 < L' r := by
    by_cases hr : 0 < l r
    · simpa only [L',ite_eq_left hr] using hr
    · simpa only [L',ite_eq_right hr] using hL r
  have hLe (r : ℝ) : L' r ≤ L r := by
    by_cases hr : 0 < l r
    · simpa only [L',ite_eq_left hr] using hlL r
    · simp only [L',ite_eq_right hr,le_refl]
  have hSupp' (r : ℝ) (hr : Real.exp r ≤ T) :
      FixedRankDistributionSupported (Y' r)
        {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁} := by
    by_cases hx : 0 < l r
    · simpa only [Y',ite_eq_left hx] using hSupp r hr
    · intro F _
      simp only [Y',ite_eq_right hx,inner_zero_left]
  have hCost' (r : ℝ) (hr : Real.exp r ≤ T) : ‖Y' r‖ ≤ N r := by
    by_cases hx : 0 < l r
    · simpa only [Y',ite_eq_left hx] using hCost r hr
    · rw [show Y' r = 0 from ite_eq_right hx,norm_zero]
      exact (norm_nonneg _).trans (hCost r hr)
  have hBorel' (F : SmoothFixedRankFields n rank) :
      Measurable (fun r => ⟪Y' r,fixedRankSobolevJet n rank (L r) F⟫_ℝ) := by
    have hEq (r : ℝ) :
        ⟪Y' r,fixedRankSobolevJet n rank (L r) F⟫_ℝ =
          if 0 < l r then ⟪Y r,fixedRankSobolevJet n rank (L r) F⟫_ℝ else 0 := by
      by_cases hx : 0 < l r <;> simp only [Y',hx,ite_true,ite_false,inner_zero_left]
    simp_rw [hEq]
    exact (hBorel F).ite hm measurable_const
  let P r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL' r).le (Y' r)
  obtain ⟨J,hI,hE,hPair⟩ := hM15 n hn V T hT hT₁ h hh hh₁ hLim L' hL'm hL' hLe Y'
    hSupp' hBorel' N hN hCost' P (Or.inl rfl)
  have hEq : P = U := by
    funext r
    by_cases hr : 0 < l r
    · change fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (L := L' r) (hL' r).le (Y' r) =
        fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (L := l r) (hl r) (Y r)
      have hLr : L' r = l r := ite_eq_left hr
      simp only [Y',ite_eq_left hr]
      have hSame (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b →
          fixedRankDistributionPrimitive (rank:=rank) hn (hL r) ha (Y r) =
            fixedRankDistributionPrimitive (rank:=rank) hn (hL r) hb (Y r) := by
        rintro rfl
        rfl
      exact hSame _ _ (hL' r).le (hl r) hLr
    · have hz : l r = 0 := le_antisymm (le_of_not_gt hr) (hl r)
      have hu : U r = 0 := by
        have hK (l : ℝ) (hl : 0 ≤ l) : l = 0 →
            fixedRankDistributionPrimitive (rank:=rank) hn (hL r) hl (Y r) = 0 := by
          rintro rfl
          exact fixedRankDistributionPrimitive_zero hn (hL r) (Y r)
        exact hK (l r) (hl r) hz
      change fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL' r).le (Y' r) = _
      rw [show Y' r = 0 from ite_eq_right hr,map_zero,hu]
  exact ⟨J,hEq ▸ hI,hEq ▸ hE,hEq ▸ hPair⟩

theorem fixedRankDistribution_subinterval_Borel_M15 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ a b : ℝ → ℝ, Measurable a → Measurable b →
    ∀ ha : ∀ r, 0 ≤ a r, ∀ hb : ∀ r, 0 ≤ b r, (∀ r, a r ≤ b r) → (∀ r, b r ≤ L r) →
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ)) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r)
      - fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)
    ∃ J : fixedRankSobolevSpace n rank 1,
      Integrable (fun r => ‖U r‖^2) τ ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        Integrable (fun r => ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hM15⟩ := fixedRankDistribution_nonneg_primitive_Borel_M15 (rank:=rank) hB₁
  refine ⟨4*C,by positivity,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL a b ham hbm ha hb hab hbL Y hSupp hBorel N hN hCost U
  let A r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (ha r) (Y r)
  let B r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hb r) (Y r)
  obtain ⟨J,hIA,hEA,hPairA⟩ := hM15 n hn V T hT hT₁ h hh hh₁ hLim a ham ha
    (fun r => (hab r).trans (hbL r)) Y hSupp hBorel N hN hCost
  obtain ⟨K,hIB,hEB,hPairB⟩ := hM15 n hn V T hT hT₁ h hh hh₁ hLim b hbm hb
    hbL Y hSupp hBorel N hN hCost
  let H := Lp (FixedRankValueJet n rank) 2 (round n)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : SecondCountableTopology H := roundLp_two_secondCountable n (FixedRankValueJet n rank)
  have hLm : Measurable L := measurable_const.mul Real.measurable_exp
  have hAm : Measurable (fun r => (A r).val) :=
    fixedRankPrimitive_value_borel hn ham (fun r => (ha r)) hLm hL Y hBorel
  have hBm : Measurable (fun r => (B r).val) :=
    fixedRankPrimitive_value_borel hn hbm (fun r => (hb r)) hLm hL Y hBorel
  have hUm : Measurable (fun r => ‖B r-A r‖^2) := (hBm.sub hAm).norm.pow_const 2
  obtain ⟨hIU,hEU,hPairU⟩ := weak_heat_difference (fun r => (fixedRankRescale n rank (hL r)).toLinearMap)
    B A K J hIB hIA hUm.aestronglyMeasurable hEB hEA hPairB hPairA
  exact ⟨K-J,hIU,hEU.trans_eq (by ring),hPairU⟩

/-- The weak operator difference agrees with the actual heat integral on
the subinterval for every smooth volume load. -/
theorem fixedRankDistribution_subinterval_load (hn : 0 < n) {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {Y : fixedRankSobolevSpace n rank t} (F : SmoothFixedRankFields n rank)
    (hF : FixedRankDistributionLoad Y F.val) :
    ∃ U : SmoothFixedRankFields n rank,
      (∀ x, U.val x = ∫ l in a..b,fixedRankRotationHeat hn (Real.toNNReal l) F.val x) ∧
      fixedRankDistributionPrimitive (rank:=rank) hn ht hb Y-fixedRankDistributionPrimitive (rank:=rank) hn ht ha Y =
        fixedRankSobolevJet n rank t U := by
  let A : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn a F.val,
    fixedRankHeatPrimitiveSingle_contDiff hn ha (smoothFixedRank F)⟩
  let B : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn b F.val,
    fixedRankHeatPrimitiveSingle_contDiff hn hb (smoothFixedRank F)⟩
  refine ⟨B-A,?_,?_⟩
  · intro x
    have hf : Continuous (fun l : ℝ => fixedRankRotationHeat hn (Real.toNNReal l) F.val x) :=
      (fixedRankRotationHeat_joint_continuous hn (smoothFixedRank F)).comp (continuous_id.prodMk continuous_const)
    have h := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a b)
    change (∫ l in 0..b,fixedRankRotationHeat hn (Real.toNNReal l) F.val x) -
      (∫ l in 0..a,fixedRankRotationHeat hn (Real.toNNReal l) F.val x) = _
    exact sub_eq_of_eq_add' h.symm
  · rw [fixedRankDistributionPrimitive_load hn ht ha (smoothFixedRank F) hF,
      fixedRankDistributionPrimitive_load hn ht hb (smoothFixedRank F) hF,map_sub]

end YauGap.Selection
