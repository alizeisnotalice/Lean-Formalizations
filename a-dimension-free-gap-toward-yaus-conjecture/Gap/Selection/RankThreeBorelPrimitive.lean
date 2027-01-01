module
public import Gap.Selection.RankThreeUnscale
public import Gap.Selection.LpJointRepresentative
public import Gap.Selection.LpParamRescale
public import Gap.Geometry.LocalJetsMeasurable

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne
variable {n : ℕ}

theorem rankThreeDistributionPrimitive_rescaled_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : rankThreeSobolevSpace n t) (W : SmoothRankThreeFields n) :
    ⟪rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hL Y),rankThreeSobolevJet n 1 W⟫_ℝ =
      ⟪Y,rankThreeSobolevJet n t
        ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad 1 W).val,
          rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad 1 W))⟩⟫_ℝ := by
  let J := rankThreeSobolevJet n t
  let U : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad 1 W).val,
    rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad 1 W))⟩
  let P := rankThreeDistributionPrimitive hn ht hL
  let S := rankThreeRescale n ht
  let W₁ := rankThreeSobolevJet n 1 W
  have hC : IsClosed {y : rankThreeSobolevSpace n t | ⟪S (P y),W₁⟫_ℝ = ⟪y,J U⟫_ℝ} :=
    isClosed_eq ((S.continuous.comp P.continuous).inner continuous_const)
      (continuous_id.inner continuous_const)
  exact (rankThreeSobolevJet_dense n t).induction_on Y hC (fun V => by
    let X : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t V).val,
      rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t V))⟩
    change ⟪S (P (J V)),W₁⟫_ℝ = ⟪J V,J U⟫_ℝ
    have hP : P (J V) = J X := rankThreeDistributionPrimitive_eq hn ht hL V
    have hS : S (J X) = rankThreeSobolevJet n 1 X := rankThreeRescale_eq ht X
    rw [hP,hS,real_inner_comm W₁ (rankThreeSobolevJet n 1 X)]
    change ⟪rankThreeSobolevJet n 1 W,rankThreeSobolevJet n 1 X⟫_ℝ = ⟪J V,J U⟫_ℝ
    rw [rankThreeSobolevJet_as_load hn zero_le_one W X,rankThreeSobolevJet_as_load hn ht.le V U]
    exact rankThree_primitive_pair_symm hn hL (smoothRankThree (rankThreeShiftLoad 1 W))
      (smoothRankThree (rankThreeShiftLoad t V)))

set_option maxHeartbeats 950000 in
theorem rankThreeSmoothPrimitive_fixedJet_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (W : SmoothRankThreeFields n) :
    @Measurable R (rankThreeSobolevSpace n 1) _ (borel _)
      (fun r => rankThreeSobolevJet n 1
        ⟨rankThreeHeatPrimitiveSingle hn (L r) W.val,
          rankThreeHeatPrimitiveSingle_contDiff hn (hL r) (smoothRankThree W)⟩) := by
  let A := rankThreeSobolevSpace n 1
  letI : SecondCountableTopology (Lp (RankThreeValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (RankThreeValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let P (r : R) := rankThreeHeatPrimitiveSingle hn (L r) W.val
  have hP (r : R) : ContDiff ℝ ∞ (P r) :=
    rankThreeHeatPrimitiveSingle_contDiff hn (hL r) (smoothRankThree W)
  have hV : Measurable (fun q : R × Amb n => W.val q.2) :=
    (smoothRankThree W).continuous.measurable.comp measurable_snd
  have hPm : Measurable (Function.uncurry P) :=
    rankThree_primitive_measurable hn (L := L) hLm hL (V := fun _ : R => W.val) hV
  have hJm : Measurable (fun q : R × Amb n => rankThreeScaledFullJet 1 (P q.1) q.2) :=
    rankThree_full_jet_measurable (U := P) hPm hP
  apply measurable_of_inner_dense (D := SmoothRankThreeFields n) (H := A)
    (rankThreeSobolevJet n 1) (rankThreeSobolevJet_dense n 1)
  intro V
  have hI : ∀ r, ⟪rankThreeSobolevJet n 1 ⟨P r,hP r⟩,rankThreeSobolevJet n 1 V⟫_ℝ =
      ∫ x,⟪rankThreeScaledFullJet 1 (P r) x,rankThreeScaledFullJet 1 V.val x⟫_ℝ ∂round n :=
    fun r => rankThreeSobolevJet_inner zero_le_one ⟨P r,hP r⟩ V
  have hJv : Continuous (rankThreeScaledFullJet 1 V.val) :=
    rankThreeScaledCutJet_continuous 1 continuous_const (smoothRankThree V)
  rw [funext hI]
  have hJv' : Measurable (fun q : R × Amb n => rankThreeScaledFullJet 1 V.val q.2) :=
    hJv.measurable.comp measurable_snd
  have hBoth : StronglyMeasurable
      (fun q : R × Amb n => ⟪rankThreeScaledFullJet 1 (P q.1) q.2,rankThreeScaledFullJet 1 V.val q.2⟫_ℝ) :=
    (hJm.inner hJv').stronglyMeasurable
  exact hBoth.integral_prod_right'.measurable

/-- Borel weak pairings of the initial distributions against each fixed
smooth tensor test determine a Borel trajectory of actual primitive jets
at the fixed unit norm scale. -/
theorem rankThreePrimitive_rescaled_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (ht : ∀ r, 0 < t r) (Y : (r : R) → rankThreeSobolevSpace n (t r))
    (hY : ∀ W : SmoothRankThreeFields n, Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ)) :
    @Measurable R (rankThreeSobolevSpace n 1) _ (borel _)
      (fun r => rankThreeRescale n (ht r) (rankThreeDistributionPrimitive hn (ht r) (hL r) (Y r))) := by
  let A := rankThreeSobolevSpace n 1
  letI : SecondCountableTopology (Lp (RankThreeValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (RankThreeValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let Y₁ (r : R) : A := ContinuousLinearMap.adjoint (rankThreeUnscale n (ht r)) (Y r)
  have hYm : Measurable Y₁ := by
    apply measurable_of_inner_dense (D := SmoothRankThreeFields n) (H := A)
      (rankThreeSobolevJet n 1) (rankThreeSobolevJet_dense n 1)
    intro W
    have hEq (r : R) : ⟪Y₁ r,rankThreeSobolevJet n 1 W⟫_ℝ =
        ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ := by
      unfold Y₁
      rw [ContinuousLinearMap.adjoint_inner_left,rankThreeUnscale_eq (ht r) W]
    simpa only [hEq] using hY W
  apply measurable_of_inner_dense (D := SmoothRankThreeFields n) (H := A)
    (rankThreeSobolevJet n 1) (rankThreeSobolevJet_dense n 1)
  intro W
  let U (r : R) : SmoothRankThreeFields n :=
    ⟨rankThreeHeatPrimitiveSingle hn (L r) (rankThreeShiftLoad 1 W).val,
      rankThreeHeatPrimitiveSingle_contDiff hn (hL r) (smoothRankThree (rankThreeShiftLoad 1 W))⟩
  have hUm : Measurable (fun r => rankThreeSobolevJet n 1 (U r)) :=
    rankThreeSmoothPrimitive_fixedJet_borel hn hLm hL (rankThreeShiftLoad 1 W)
  have hEq (r : R) :
      ⟪rankThreeRescale n (ht r) (rankThreeDistributionPrimitive hn (ht r) (hL r) (Y r)),
        rankThreeSobolevJet n 1 W⟫_ℝ = ⟪Y₁ r,rankThreeSobolevJet n 1 (U r)⟫_ℝ := by
    rw [rankThreeDistributionPrimitive_rescaled_test]
    unfold Y₁
    rw [ContinuousLinearMap.adjoint_inner_left,rankThreeUnscale_eq (ht r) (U r)]
  simp_rw [hEq]
  exact hYm.inner hUm


/-- Weak measurability of the sources on every fixed smooth test supplies
both forms of measurability in the actual distribution estimate. -/
theorem rankThreePrimitive_jointRepresentative {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (htm : Measurable t) (ht : ∀ r, 0 < t r) (Y : (r : R) → rankThreeSobolevSpace n (t r))
    (hY : ∀ W : SmoothRankThreeFields n, Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (t r) W⟫_ℝ)) :
    let U r := rankThreeDistributionPrimitive hn (ht r) (hL r) (Y r)
    Measurable (fun r => ‖U r‖^2) ∧
    ∃ Z : R → Amb n → RankThreeValueJet n, StronglyMeasurable (Function.uncurry Z) ∧
      ∀ r, Z r =ᵐ[round n] scaleFirstSquare (Real.sqrt (t r)) (U r).val := by
  intro U
  let A := rankThreeSobolevSpace n 1
  let H := Lp (RankThreeValueJet n) 2 (round n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := roundLp_two_secondCountable n (RankThreeValueJet n)
  let X r := rankThreeRescale n (ht r) (U r)
  have hX : Measurable X := rankThreePrimitive_rescaled_borel hn hLm hL ht Y hY
  have hV : Measurable (fun r => (X r).val) := continuous_subtypeVal.measurable.comp hX
  have hInv : Measurable (fun r => Real.sqrt (t r)⁻¹) := Real.continuous_sqrt.measurable.comp htm.inv
  have hOriginal : (fun r => (U r).val) = fun r => scaleFirstSquare (Real.sqrt (t r)⁻¹) (X r).val :=
    funext (fun r => congrArg Subtype.val (rankThreeUnscale_rescale (ht r) (U r)).symm)
  have hUnscaled : Measurable (fun r => (U r).val) := hOriginal ▸ (scaleFirstSquare_measurable hInv hV)
  refine ⟨hUnscaled.norm.pow_const 2,?_⟩
  exact lp_two_jointRepresentative hV

end YauGap.Selection
