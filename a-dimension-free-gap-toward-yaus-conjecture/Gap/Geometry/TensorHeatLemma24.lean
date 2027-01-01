module

public import Gap.Geometry.RoundScalarHessianBound
public import Gap.Geometry.RoughHeatSecondDerivativeBound

/-! # Lemma 2.4. Tensor heat commutation and dimension-free smoothing -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YauGap.Paper

open YauGap.Geometry YauGap.Selection YauGap.Recovery

/-- The smooth domain of the two true tensor semigroups on the sphere. -/
def SmoothSymmetricRoundTensor {n : ℕ} (V : Amb n → End n) : Prop :=
  ContDiff ℝ ∞ V ∧ TangentRoundTensor V ∧
    ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ

/-- The two formulas (T13), with all contractions intrinsic on the scaled sphere. -/
def TensorHeatDivergence {n : ℕ} (hn : 0 < n) (V : Amb n → End n) : Prop :=
  (∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    divTensor (roughLapTensor V) x =
      roughLapVector (divTensor V) x + (((n : ℝ)+2)/(n : ℝ)) • divTensor V x -
        (2/(n : ℝ)) • gradS (roundTensorTrace V) x) ∧
  (∀ t : NNReal, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → divTensor V y = gradS (roundTensorTrace V) y) →
    divTensor (roundRoughHeat hn t V) x =
      roughDivergenceFactor n (t : ℝ) • gradS (scalarRotationHeat hn t (roundTensorTrace V)) x)

/-- The real tensor half of (T15) with a common dimension-free constant. -/
def TensorHeatSmoothing {n : ℕ} (hn : 0 < n) (C : ℝ) (V : Amb n → End n) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    let U := roundRoughHeat hn (Real.toNNReal t) V
    (2*t*Real.exp (-C*t)*tensorGradientSq U x ≤
      heatApply (Heat.kernel n) t (fun y => hsSq (V y)) x - hsSq (U x)) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ‖Geometry.tensorCoordinates (V y)‖ ≤ M) →
      Real.sqrt (tensorGradientSq U x) ≤ C*M/Real.sqrt t ∧
      Real.sqrt (tensorHessianSq U x) ≤ C*M/t

/-- The real scalar half of (T15) with the same constant. -/
def ScalarHeatSmoothing {n : ℕ} (C : ℝ) (f : Amb n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    let u := heatApply (Heat.kernel n) t f
    (2*t*Real.exp (-C*t)*‖gradS u x‖^2 ≤
      heatApply (Heat.kernel n) t (fun y => f y^2) x - u x^2) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → |f y| ≤ M) →
      ‖gradS u x‖ ≤ C*M/Real.sqrt t ∧
      ‖Geometry.tensorCoordinates (hessS u x)‖ ≤ C*M/t

/-- The exact trace law, naturality and stationarity, (T13), (T14), and
the scalar and tensor estimates in (T15). -/
theorem lemma_2_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      let hn0 : 0 < n := by omega
      let Q := tensorRotationHeat hn0
      let P := scalarRotationHeat hn0
      let H := roundRoughHeat hn0
      (∀ (t : NNReal) (V : Amb n → End n), Continuous V →
        (∀ x, roundTensorTrace (Q t V) x = P t (roundTensorTrace V) x) ∧
        (StationaryRoundTensor V → StationaryRoundTensor (Q t V))) ∧
      (∀ (t : NNReal) (f : Amb n → ℝ), ContDiff ℝ ∞ f →
        (∀ x, gradS (P t f) x = vectorRotationHeat hn0 t (gradS f) x) ∧
        (∀ x, hessS (P t f) x = Q t (hessS f) x) ∧
        (∀ x, lapS (P t f) x = P t (lapS f) x)) ∧
      (∀ (t : NNReal) (V : Amb n → End n), ContDiff ℝ ∞ V →
        (∀ x, divTensor (Q t V) x = vectorRotationHeat hn0 t (divTensor V) x) ∧
        (∀ x u, covDTensor (Q t V) x u =
          ∫ g : TensorRotationGroup n,
            rotateTensor g (fun y => covDTensor V y ((g : End n) u)) x
            ∂tensorHeatLaw n hn0 t)) ∧
      (∀ (V : Amb n → End n), SmoothSymmetricRoundTensor V →
        TensorHeatDivergence hn0 V ∧
        (∀ (t : NNReal) (x : Amb n),
          Q t V x = restoreRotationTrace (t : ℝ) (H t V) (P t (roundTensorTrace V)) x) ∧
        TensorHeatSmoothing hn0 C V) ∧
      (∀ (f : Amb n → ℝ), ContDiff ℝ ∞ f → ScalarHeatSmoothing C f) := by
  let C := Real.exp 6 + 16
  have hExp : 0 ≤ Real.exp 6 := (Real.exp_pos _).le
  have hC : 0 < C := by dsimp [C]; linarith
  have h12 : 12 ≤ C := by dsimp [C]; linarith
  have h2 : 2 ≤ C := by dsimp [C]; linarith
  have hc6 : Real.exp 6 ≤ C := by dsimp [C]; linarith
  have hc64 : Real.exp 6+4 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro n hn
  let hn0 : 0 < n := by omega
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t V hV
    exact ⟨tensorRotationHeat_trace hn0 t hV,tensorRotationHeat_stationary hn0 t hV⟩
  · intro t f hf
    exact ⟨gradS_rotationHeat hn0 t hf,hessS_rotationHeat hn0 t hf,lapS_rotationHeat hn0 t hf⟩
  · intro t V hV
    exact ⟨divTensor_rotationHeat hn0 t hV,covDTensor_tensorRotationHeat hn0 t hV⟩
  · rintro V ⟨hV,hTan,hSym⟩
    refine ⟨⟨fun x hx => divTensor_roughLapTensor hn0 hV hTan hSym hx,
      fun t x hx hD => roundRoughHeat_divergence hn0 t hV hD hx⟩,
      fun t x => round_tensor_rotation_formula hn0 t V x,?_⟩
    unfold TensorHeatSmoothing
    intro t ht ht' x hx
    let U := roundRoughHeat hn0 (Real.toNNReal t) V
    have hVar := roundRoughHeat_gradient_variance hn ht hV hTan hSym hx
    have hWeight : Real.exp (-C*t) ≤ Real.exp (-12*t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg h12) ht.le
    refine ⟨?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight (by positivity))
        (tensorGradientSq_nonneg U x)).trans hVar
    · intro M hM hBound
      exact ⟨(roundRoughHeat_gradient_sup hn ht ht' hM hV hTan hSym hBound hx).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc6 hM) (Real.sqrt_nonneg _)),
        (roundRoughHeat_hessian_sup hn ht ht' hM hV hTan hSym hBound hx).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc64 hM) ht.le)⟩
  · intro f hf
    unfold ScalarHeatSmoothing
    intro t ht _ht' x hx
    let u := heatApply (Heat.kernel n) t f
    have hWeight : Real.exp (-C*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hC ht])
    refine ⟨?_,?_⟩
    · have hV := round_heat_pointwise_gradient_variance hn0 ht hf hx
      have hwt : 0 ≤ 2*t := by positivity
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hwt)
        (sq_nonneg (‖gradS u x‖))
      rw [mul_one] at h
      exact h.trans hV
    · intro M hM hBound
      have hG := round_heat_pointwise_gradient_sup hn0 ht hM hf hx hBound
      have hS : Real.sqrt t ≤ Real.sqrt (2*t) := Real.sqrt_le_sqrt (by linarith)
      have hG' := hG.trans (div_le_div_of_nonneg_left hM (Real.sqrt_pos.mpr ht) hS)
      have h1 : 1 ≤ C := le_trans (by norm_num) h2
      refine ⟨hG'.trans ?_,(round_heat_pointwise_hessian_sup hn0 ht hM hf hx hBound).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hM) ht.le)⟩
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hM h1) (Real.sqrt_nonneg _)

end YauGap.Paper
