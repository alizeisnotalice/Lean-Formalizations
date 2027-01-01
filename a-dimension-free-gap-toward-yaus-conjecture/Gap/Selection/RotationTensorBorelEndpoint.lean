module
public import Gap.Geometry.TensorJetRescale
public import Gap.Selection.RotationTensorDistributionEndpoint
public import Gap.Selection.LpJointRepresentative
public import Gap.Selection.LpParamRescale
public import Gap.Geometry.LocalJetsMeasurable

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry
variable {n : ℕ}

theorem tensorDistributionEnd_rescaled_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (Y : tensorSobolevSpace n t) (W : SmoothTensorFields n) :
    ⟪tensorRescale n ht (tensorDistributionEnd hn ht hL Y),tensorSobolevJet n 1 W⟫_ℝ =
      ⟪Y,tensorSobolevJet n t
        (tensorHeatEndField hn L (tensorShiftLoad 1 W))⟫_ℝ := by
  let J := tensorSobolevJet n t
  let U : SmoothTensorFields n := tensorHeatEndField hn L (tensorShiftLoad 1 W)
  let P := tensorDistributionEnd hn ht hL
  let S := tensorRescale n ht
  let W₁ := tensorSobolevJet n 1 W
  have hC : IsClosed {y : tensorSobolevSpace n t | ⟪S (P y),W₁⟫_ℝ = ⟪y,J U⟫_ℝ} :=
    isClosed_eq ((S.continuous.comp P.continuous).inner continuous_const)
      (continuous_id.inner continuous_const)
  exact (tensorSobolevJet_dense n t).induction_on Y hC (fun V => by
    let X : SmoothTensorFields n := tensorHeatEndField hn L (tensorShiftLoad t V)
    change ⟪S (P (J V)),W₁⟫_ℝ = ⟪J V,J U⟫_ℝ
    have hP : P (J V) = J X := tensorDistributionEnd_eq hn ht hL V
    have hS : S (J X) = tensorSobolevJet n 1 X := tensorRescale_eq ht X
    rw [hP,hS,real_inner_comm W₁ (tensorSobolevJet n 1 X)]
    change ⟪tensorSobolevJet n 1 W,tensorSobolevJet n 1 X⟫_ℝ = ⟪J V,J U⟫_ℝ
    rw [tensorSobolevJet_as_load hn zero_le_one W X,tensorSobolevJet_as_load hn ht.le V U]
    exact tensorHeatEndField_pair_symm hn L (tensorShiftLoad 1 W) (tensorShiftLoad t V))

set_option maxHeartbeats 950000 in
theorem tensorSmoothEnd_fixedJet_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 < L r)
    (W : SmoothTensorFields n) :
    @Measurable R (tensorSobolevSpace n 1) _ (borel _)
      (fun r => tensorSobolevJet n 1 (tensorHeatEndField hn (L r) W)) := by
  let A := tensorSobolevSpace n 1
  letI : SecondCountableTopology (Lp (TensorValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (TensorValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let P (r : R) := (tensorHeatEndField hn (L r) W).val
  have hP (r : R) : ContDiff ℝ ∞ (P r) := smoothTensor (tensorHeatEndField hn (L r) W)
  have hPm : Measurable (Function.uncurry P) := by
    have h := (tensorRotationHeat_joint_continuous hn (smoothTensor W).continuous).measurable.comp
      ((hLm.comp measurable_fst).prodMk measurable_snd)
    exact (hLm.comp measurable_fst).smul h
  have hJm : Measurable (fun q : R × Amb n => tensorScaledFullJet 1 (P q.1) q.2) :=
    tensor_full_jet_measurable (U := P) hPm hP
  apply measurable_of_inner_dense (D := SmoothTensorFields n) (H := A)
    (tensorSobolevJet n 1) (tensorSobolevJet_dense n 1)
  intro V
  have hI : ∀ r, ⟪tensorSobolevJet n 1 ⟨P r,hP r⟩,tensorSobolevJet n 1 V⟫_ℝ =
      ∫ x,⟪tensorScaledFullJet 1 (P r) x,tensorScaledFullJet 1 V.val x⟫_ℝ ∂round n :=
    fun r => tensorSobolevJet_inner zero_le_one ⟨P r,hP r⟩ V
  have hJv : Continuous (tensorScaledFullJet 1 V.val) :=
    tensorScaledCutJet_continuous 1 continuous_const (smoothTensor V)
  rw [funext hI]
  have hJv' : Measurable (fun q : R × Amb n => tensorScaledFullJet 1 V.val q.2) :=
    hJv.measurable.comp measurable_snd
  have hBoth : StronglyMeasurable
      (fun q : R × Amb n => ⟪tensorScaledFullJet 1 (P q.1) q.2,tensorScaledFullJet 1 V.val q.2⟫_ℝ) :=
    (hJm.inner hJv').stronglyMeasurable
  exact hBoth.integral_prod_right'.measurable

/-- Borel weak pairings of the initial distributions against each fixed
smooth tensor test determine a Borel trajectory of actual scaled heat-endpoint jets
at the fixed unit norm scale. -/
theorem tensorEnd_rescaled_borel {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 < L r)
    (ht : ∀ r, 0 < t r) (Y : (r : R) → tensorSobolevSpace n (t r))
    (hY : ∀ W : SmoothTensorFields n, Measurable (fun r => ⟪Y r,tensorSobolevJet n (t r) W⟫_ℝ)) :
    @Measurable R (tensorSobolevSpace n 1) _ (borel _)
      (fun r => tensorRescale n (ht r) (tensorDistributionEnd hn (ht r) (hL r) (Y r))) := by
  let A := tensorSobolevSpace n 1
  letI : SecondCountableTopology (Lp (TensorValueJet n) 2 (round n)) :=
    roundLp_two_secondCountable n (TensorValueJet n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let Y₁ (r : R) : A := ContinuousLinearMap.adjoint (tensorUnscale n (ht r)) (Y r)
  have hYm : Measurable Y₁ := by
    apply measurable_of_inner_dense (D := SmoothTensorFields n) (H := A)
      (tensorSobolevJet n 1) (tensorSobolevJet_dense n 1)
    intro W
    have hEq (r : R) : ⟪Y₁ r,tensorSobolevJet n 1 W⟫_ℝ =
        ⟪Y r,tensorSobolevJet n (t r) W⟫_ℝ := by
      unfold Y₁
      rw [ContinuousLinearMap.adjoint_inner_left,tensorUnscale_eq (ht r) W]
    simpa only [hEq] using hY W
  apply measurable_of_inner_dense (D := SmoothTensorFields n) (H := A)
    (tensorSobolevJet n 1) (tensorSobolevJet_dense n 1)
  intro W
  let U (r : R) : SmoothTensorFields n :=
    tensorHeatEndField hn (L r) (tensorShiftLoad 1 W)
  have hUm : Measurable (fun r => tensorSobolevJet n 1 (U r)) :=
    tensorSmoothEnd_fixedJet_borel hn hLm hL (tensorShiftLoad 1 W)
  have hEq (r : R) :
      ⟪tensorRescale n (ht r) (tensorDistributionEnd hn (ht r) (hL r) (Y r)),
        tensorSobolevJet n 1 W⟫_ℝ = ⟪Y₁ r,tensorSobolevJet n 1 (U r)⟫_ℝ := by
    rw [tensorDistributionEnd_rescaled_test]
    unfold Y₁
    rw [ContinuousLinearMap.adjoint_inner_left,tensorUnscale_eq (ht r) (U r)]
  simp_rw [hEq]
  exact hYm.inner hUm


/-- Weak measurability of the sources on every fixed smooth test supplies
both forms of measurability in the actual distribution estimate. -/
theorem tensorEnd_jointRepresentative {R : Type*} [MeasurableSpace R]
    (hn : 0 < n) {L t : R → ℝ} (hLm : Measurable L) (hL : ∀ r, 0 < L r)
    (htm : Measurable t) (ht : ∀ r, 0 < t r) (Y : (r : R) → tensorSobolevSpace n (t r))
    (hY : ∀ W : SmoothTensorFields n, Measurable (fun r => ⟪Y r,tensorSobolevJet n (t r) W⟫_ℝ)) :
    let U r := tensorDistributionEnd hn (ht r) (hL r) (Y r)
    Measurable (fun r => ‖U r‖^2) ∧
    ∃ Z : R → Amb n → TensorValueJet n, StronglyMeasurable (Function.uncurry Z) ∧
      ∀ r, Z r =ᵐ[round n] scaleFirstSquare (Real.sqrt (t r)) (U r).val := by
  intro U
  let A := tensorSobolevSpace n 1
  let H := Lp (TensorValueJet n) 2 (round n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := roundLp_two_secondCountable n (TensorValueJet n)
  let X r := tensorRescale n (ht r) (U r)
  have hX : Measurable X := tensorEnd_rescaled_borel hn hLm hL ht Y hY
  have hV : Measurable (fun r => (X r).val) := continuous_subtypeVal.measurable.comp hX
  have hInv : Measurable (fun r => Real.sqrt (t r)⁻¹) := Real.continuous_sqrt.measurable.comp htm.inv
  have hOriginal : (fun r => (U r).val) = fun r => scaleFirstSquare (Real.sqrt (t r)⁻¹) (X r).val :=
    funext (fun r => congrArg Subtype.val (tensorUnscale_rescale (ht r) (U r)).symm)
  have hUnscaled : Measurable (fun r => (U r).val) := hOriginal ▸ (scaleFirstSquare_measurable hInv hV)
  refine ⟨hUnscaled.norm.pow_const 2,?_⟩
  exact lp_two_jointRepresentative hV

end YauGap.Selection
