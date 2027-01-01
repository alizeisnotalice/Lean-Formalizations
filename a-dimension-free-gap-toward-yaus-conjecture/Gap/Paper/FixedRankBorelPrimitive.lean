module
public import Gap.Paper.FixedRankUnscale
public import Gap.Selection.LpJointRepresentative
public import Gap.Selection.LpParamRescale
public import Gap.Paper.FixedRankJetsMeasurable
public import Gap.Paper.FixedRankDistributionM15
public import Gap.Paper.FixedRankDistributionEndpoint
public import Gap.Core.Measure.ParamIntegral

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne
variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankDistributionPrimitive_rescaled_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : fixedRankSobolevSpace n rank t) (W : SmoothFixedRankFields n rank) :
    ⟪fixedRankRescale n rank ht (fixedRankDistributionPrimitive (rank:=rank) hn ht hL Y),fixedRankSobolevJet n rank 1 W⟫_ℝ =
      ⟪Y,fixedRankSobolevJet n rank t
        ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad 1 W).val,
          fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad 1 W))⟩⟫_ℝ := by
  let J := fixedRankSobolevJet n rank t
  let U : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad 1 W).val,
    fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad 1 W))⟩
  let P := fixedRankDistributionPrimitive (rank:=rank) hn ht hL
  let S := fixedRankRescale n rank ht
  let W₁ := fixedRankSobolevJet n rank 1 W
  have hC : IsClosed {y : fixedRankSobolevSpace n rank t | ⟪S (P y),W₁⟫_ℝ = ⟪y,J U⟫_ℝ} :=
    isClosed_eq ((S.continuous.comp P.continuous).inner continuous_const)
      (continuous_id.inner continuous_const)
  exact (fixedRankSobolevJet_dense n rank t).induction_on Y hC (fun V => by
    let X : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t V).val,
      fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t V))⟩
    change ⟪S (P (J V)),W₁⟫_ℝ = ⟪J V,J U⟫_ℝ
    have hP : P (J V) = J X := fixedRankDistributionPrimitive_eq (rank:=rank) hn ht hL V
    have hS : S (J X) = fixedRankSobolevJet n rank 1 X := fixedRankRescale_eq ht X
    rw [hP,hS,real_inner_comm W₁ (fixedRankSobolevJet n rank 1 X)]
    change ⟪fixedRankSobolevJet n rank 1 W,fixedRankSobolevJet n rank 1 X⟫_ℝ = ⟪J V,J U⟫_ℝ
    rw [fixedRankSobolevJet_as_load hn zero_le_one W X,fixedRankSobolevJet_as_load hn ht.le V U]
    exact fixedRank_primitive_pair_symm hn hL (smoothFixedRank (fixedRankShiftLoad 1 W))
      (smoothFixedRank (fixedRankShiftLoad t V)))

set_option maxHeartbeats 950000 in
theorem fixedRankSmoothPrimitive_fixedJet_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (W : SmoothFixedRankFields n rank) :
    @Measurable R (fixedRankSobolevSpace n rank 1) _ (borel _)
      (fun r => fixedRankSobolevJet n rank 1
        ⟨fixedRankHeatPrimitiveSingle hn (L r) W.val,
          fixedRankHeatPrimitiveSingle_contDiff hn (hL r) (smoothFixedRank W)⟩) := by
  let A := fixedRankSobolevSpace n rank 1
  letI : SecondCountableTopology (Lp (FixedRankValueJet n rank) 2 (round n)) :=
    roundLp_two_secondCountable n (FixedRankValueJet n rank)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let P (r : R) := fixedRankHeatPrimitiveSingle hn (L r) W.val
  have hP (r : R) : ContDiff ℝ ∞ (P r) :=
    fixedRankHeatPrimitiveSingle_contDiff hn (hL r) (smoothFixedRank W)
  have hV : Measurable (fun q : R × Amb n => W.val q.2) :=
    (smoothFixedRank W).continuous.measurable.comp measurable_snd
  have hPm : Measurable (Function.uncurry P) := by
    let G (q : R × Amb n) (a : ℝ) := fixedRankRotationHeat hn a.toNNReal W.val q.2
    have hG : Measurable (Function.uncurry G) :=
      (fixedRankRotationHeat_joint_continuous hn (smoothFixedRank W)).measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (measurable_primitive hG.stronglyMeasurable (hLm.comp measurable_fst)
      (fun q => hL q.1)).measurable
  have hJm : Measurable (fun q : R × Amb n => fixedRankScaledFullJet 1 (P q.1) q.2) :=
    fixedRank_full_jet_measurable (U := P) hPm hP
  apply measurable_of_inner_dense (D := SmoothFixedRankFields n rank) (H := A)
    (fixedRankSobolevJet n rank 1) (fixedRankSobolevJet_dense n rank 1)
  intro V
  have hI : ∀ r, ⟪fixedRankSobolevJet n rank 1 ⟨P r,hP r⟩,fixedRankSobolevJet n rank 1 V⟫_ℝ =
      ∫ x,⟪fixedRankScaledFullJet 1 (P r) x,fixedRankScaledFullJet 1 V.val x⟫_ℝ ∂round n :=
    fun r => fixedRankSobolevJet_inner zero_le_one ⟨P r,hP r⟩ V
  have hJv : Continuous (fixedRankScaledFullJet 1 V.val) :=
    fixedRankScaledCutJet_continuous 1 continuous_const (smoothFixedRank V)
  rw [funext hI]
  have hJv' : Measurable (fun q : R × Amb n => fixedRankScaledFullJet 1 V.val q.2) :=
    hJv.measurable.comp measurable_snd
  have hBoth : StronglyMeasurable
      (fun q : R × Amb n => ⟪fixedRankScaledFullJet 1 (P q.1) q.2,fixedRankScaledFullJet 1 V.val q.2⟫_ℝ) :=
    (hJm.inner hJv').stronglyMeasurable
  exact hBoth.integral_prod_right'.measurable

/-- Borel weak pairings of the initial distributions against each fixed
smooth tensor test determine a Borel trajectory of actual primitive jets
at the fixed unit norm scale. -/
theorem fixedRankPrimitive_rescaled_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (ht : ∀ r, 0 < t r) (Y : (r : R) → fixedRankSobolevSpace n rank (t r))
    (hY : ∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (t r) W⟫_ℝ)) :
    @Measurable R (fixedRankSobolevSpace n rank 1) _ (borel _)
      (fun r => fixedRankRescale n rank (ht r) (fixedRankDistributionPrimitive (rank:=rank) hn (ht r) (hL r) (Y r))) := by
  let A := fixedRankSobolevSpace n rank 1
  letI : SecondCountableTopology (Lp (FixedRankValueJet n rank) 2 (round n)) :=
    roundLp_two_secondCountable n (FixedRankValueJet n rank)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let Y₁ (r : R) : A := ContinuousLinearMap.adjoint (fixedRankUnscale n rank (ht r)) (Y r)
  have hYm : Measurable Y₁ := by
    apply measurable_of_inner_dense (D := SmoothFixedRankFields n rank) (H := A)
      (fixedRankSobolevJet n rank 1) (fixedRankSobolevJet_dense n rank 1)
    intro W
    have hEq (r : R) : ⟪Y₁ r,fixedRankSobolevJet n rank 1 W⟫_ℝ =
        ⟪Y r,fixedRankSobolevJet n rank (t r) W⟫_ℝ := by
      unfold Y₁
      rw [ContinuousLinearMap.adjoint_inner_left,fixedRankUnscale_eq (ht r) W]
    simpa only [hEq] using hY W
  apply measurable_of_inner_dense (D := SmoothFixedRankFields n rank) (H := A)
    (fixedRankSobolevJet n rank 1) (fixedRankSobolevJet_dense n rank 1)
  intro W
  let U (r : R) : SmoothFixedRankFields n rank :=
    ⟨fixedRankHeatPrimitiveSingle hn (L r) (fixedRankShiftLoad 1 W).val,
      fixedRankHeatPrimitiveSingle_contDiff hn (hL r) (smoothFixedRank (fixedRankShiftLoad 1 W))⟩
  have hUm : Measurable (fun r => fixedRankSobolevJet n rank 1 (U r)) :=
    fixedRankSmoothPrimitive_fixedJet_borel hn hLm hL (fixedRankShiftLoad 1 W)
  have hEq (r : R) :
      ⟪fixedRankRescale n rank (ht r) (fixedRankDistributionPrimitive (rank:=rank) hn (ht r) (hL r) (Y r)),
        fixedRankSobolevJet n rank 1 W⟫_ℝ = ⟪Y₁ r,fixedRankSobolevJet n rank 1 (U r)⟫_ℝ := by
    rw [fixedRankDistributionPrimitive_rescaled_test]
    unfold Y₁
    rw [ContinuousLinearMap.adjoint_inner_left,fixedRankUnscale_eq (ht r) (U r)]
  simp_rw [hEq]
  exact hYm.inner hUm


/-- Weak measurability of the sources on every fixed smooth test supplies
both forms of measurability in the actual distribution estimate. -/
theorem fixedRankPrimitive_jointRepresentative {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 ≤ L r)
    (htm : Measurable t) (ht : ∀ r, 0 < t r) (Y : (r : R) → fixedRankSobolevSpace n rank (t r))
    (hY : ∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (t r) W⟫_ℝ)) :
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (ht r) (hL r) (Y r)
    Measurable (fun r => ‖U r‖^2) ∧
    ∃ Z : R → Amb n → FixedRankValueJet n rank, StronglyMeasurable (Function.uncurry Z) ∧
      ∀ r, Z r =ᵐ[round n] scaleFirstSquare (Real.sqrt (t r)) (U r).val := by
  intro U
  let A := fixedRankSobolevSpace n rank 1
  let H := Lp (FixedRankValueJet n rank) 2 (round n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := roundLp_two_secondCountable n (FixedRankValueJet n rank)
  let X r := fixedRankRescale n rank (ht r) (U r)
  have hX : Measurable X := fixedRankPrimitive_rescaled_borel hn hLm hL ht Y hY
  have hV : Measurable (fun r => (X r).val) := continuous_subtypeVal.measurable.comp hX
  have hInv : Measurable (fun r => Real.sqrt (t r)⁻¹) := Real.continuous_sqrt.measurable.comp htm.inv
  have hOriginal : (fun r => (U r).val) = fun r => scaleFirstSquare (Real.sqrt (t r)⁻¹) (X r).val :=
    funext (fun r => congrArg Subtype.val (fixedRankUnscale_rescale (ht r) (U r)).symm)
  have hUnscaled : Measurable (fun r => (U r).val) := hOriginal ▸ (scaleFirstSquare_measurable hInv hV)
  refine ⟨hUnscaled.norm.pow_const 2,?_⟩
  exact lp_two_jointRepresentative hV

end YauGap.Selection
