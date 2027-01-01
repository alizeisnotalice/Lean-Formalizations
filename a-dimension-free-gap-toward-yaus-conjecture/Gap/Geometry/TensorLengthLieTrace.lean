module

public import Gap.Geometry.LocalChargeDualM16
public import Gap.Selection.RotationTensorDaviesNorm

/-! # Localized trace of the true Hilbert length, controlled by rotation energy -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Heat YauGap.Moving
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem regularizedTensorLength_killing (a b x : Amb n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) {ε : ℝ} (hε : 0 < ε) :
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    let V := fun x => J (W x)
    fderiv ℝ (regularizedLength ε V) x (planeKilling a b x) =
      ⟪J (W x),J (tensorLieDerivative (planeKilling a b) W x)⟫_ℝ /
        regularizedLength ε V x := by
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let V := fun x => J (W x)
  let f := regularizedLength ε V
  let g := coordinateRotation a b
  let K := planeKilling a b
  let P := fun s => J (rotateTensor (g s) W x)
  let X := V x
  let Z := J (tensorLieDerivative K W x)
  have hV : ContDiff ℝ ∞ V := J.contDiff.comp hW
  have hf : ContDiff ℝ ∞ f := regularizedLength_smooth hε hV
  have hX : P 0 = X := by
    change J (rotateTensor (coordinateRotation a b 0) W x) = _
    rw [coordinateRotation_zero]
    simp [rotateTensor,X,V]
  have h₁ : HasDerivAt P Z 0 :=
    J.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_tensor_derivative_zero a b x hW)
  have hEq : (fun s => Real.sqrt (⟪P s,P s⟫_ℝ+ε)) = fun s => f ((g s : End n) x) := by
    funext s
    have h := tensorCoordinates_rotate_inner (g s) W W x
    exact congrArg (fun a : ℝ => Real.sqrt (a+ε)) h
  have hVal : ((g 0 : TensorRotationGroup n) : End n) x = x := by
    change (coordinateRotation a b 0 : End n) x = x
    rw [coordinateRotation_zero]
    rfl
  have h₂ := ((hf.differentiable (by simp) ((g 0 : End n) x)).hasFDerivAt).comp_hasDerivAt 0
    (coordinateRotation_curve_derivative_zero a b x)
  rw [hVal] at h₂
  have h₃ := ((h₁.inner ℝ h₁).add_const ε).sqrt
    (add_pos_of_nonneg_of_pos real_inner_self_nonneg hε).ne'
  rw [hEq,hX] at h₃
  have hE := h₂.unique h₃
  change fderiv ℝ f x (K x) = (⟪X,Z⟫_ℝ+⟪Z,X⟫_ℝ)/(2*Real.sqrt (⟪X,X⟫_ℝ+ε)) at hE
  change fderiv ℝ f x (K x) = ⟪X,Z⟫_ℝ / Real.sqrt (⟪X,X⟫_ℝ+ε)
  rw [hE]
  rw [real_inner_comm Z X]
  have hh : Real.sqrt (⟪X,X⟫_ℝ+ε) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos real_inner_self_nonneg hε)).ne'
  field_simp
  ring

theorem tensor_regularizedLength_gradS_sq_le (hn : 0 < n)
    {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) {ε : ℝ} (hε : 0 < ε)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖gradS (regularizedLength ε (fun x => tensorCoordinates (W x))) x‖^2 ≤ tensorLieEnergy W x := by
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let V := fun x => J (W x)
  let f := regularizedLength ε V
  have hPos : 0 < f x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos real_inner_self_nonneg hε)
  have hL : ‖V x‖ ≤ f x := by
    apply (sq_le_sq₀ (norm_nonneg _) hPos.le).mp
    rw [regularizedLength_sq hε.le]
    linarith only [hε]
  change ‖gradS f x‖^2 ≤ tensorLieEnergy W x
  rw [← coordinateKilling_scalar_energy hn f hx]
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hs := Fintype.sum_prod_type (fun p : RotationPlanes n =>
    hsSq (tensorLieDerivative (coordinateKilling p) W x))
  change (1/(2*(n : ℝ)))*(∑ p : RotationPlanes n, (fderiv ℝ f x (coordinateKilling p x))^2) ≤
    (1/(2*(n : ℝ)))*(∑ i, ∑ j, hsSq (tensorLieDerivative (planeKilling (e i) (e j)) W x))
  have hs' : (∑ p : RotationPlanes n, hsSq (tensorLieDerivative (coordinateKilling p) W x)) =
      ∑ i, ∑ j, hsSq (tensorLieDerivative (planeKilling (e i) (e j)) W x) := hs
  rw [← hs']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p _
  have he := regularizedTensorLength_killing (e p.1) (e p.2) x hW hε
  let Z := J (tensorLieDerivative (coordinateKilling p) W x)
  change fderiv ℝ f x (coordinateKilling p x) = ⟪V x,Z⟫_ℝ / f x at he
  change (fderiv ℝ f x (coordinateKilling p x))^2 ≤ ‖Z‖^2
  have h := (abs_real_inner_le_norm (V x) Z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg Z))
  rw [he,← sq_abs,abs_div,abs_of_pos hPos]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_iff₀ hPos,mul_comm]
  exact h

set_option maxHeartbeats 650000 in
theorem common_restricted_tensor_trace_lie (hn : 0 < n) {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂μ) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    (∫ x, hsSq (V x) ∂μ) ≤ C*D*s*h^(49/100 : ℝ)*(tensorRoundH1 (h*t) V)^2 := by
  let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
  let B := C*D*s*h^(49/100 : ℝ)
  let a := (h*t)⁻¹
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let Y := fun x => J (V x)
  let E := ∫ x, tensorLieEnergy V x ∂round n
  let M := ∫ x, hsSq (V x) ∂round n
  have hY : ContDiff ℝ ∞ Y := J.contDiff.comp hV
  have ha : 0 ≤ a := by unfold a; positivity
  have hB : 0 ≤ B := by unfold B C; positivity
  have hE : 0 ≤ E := integral_nonneg fun x => by
    unfold tensorLieEnergy
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hMi : Integrable (fun x => hsSq (V x)) (round n) :=
    round_integrable_of_continuous (hY.continuous.norm.pow 2)
  have hEi : Integrable (tensorLieEnergy V) (round n) := by
    have he (x : Amb n) := rotationTensorJet_normSq V x
    change Integrable (fun x => tensorLieEnergy V x) (round n)
    simp_rw [← he]
    exact round_integrable_of_continuous ((rotationTensorJet_continuous hV).norm.pow 2)
  have hMeq : (tensorRoundH1 (h*t) V)^2 = E+a*M := by
    unfold tensorRoundH1
    simp_rw [rotationTensorJet_normSq]
    exact Real.sq_sqrt (add_nonneg hE (mul_nonneg ha hM))
  change (∫ x,hsSq (V x) ∂μ) ≤ B*(tensorRoundH1 (h*t) V)^2
  rw [hMeq]
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(B*a+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let u := regularizedLength ε Y
  have hu : ContDiff ℝ ∞ u := regularizedLength_smooth hε hY
  have hP (x : Amb n) : u x^2 = hsSq (V x)+ε := regularizedLength_sq hε.le Y x
  have hLower : (∫ x,hsSq (V x) ∂μ) ≤ ∫ x,u x^2 ∂μ := by
    have hIY : Integrable (fun x => hsSq (V x)) μ :=
      (memLp_roundSupport hμ (hY.continuous.norm.pow 2)).integrable (by norm_num)
    have hIU : Integrable (fun x => u x^2) μ :=
      (memLp_roundSupport hμ (hu.continuous.pow 2)).integrable (by norm_num)
    exact integral_mono hIY hIU fun x => by rw [hP]; exact le_add_of_nonneg_right hε.le
  have hPoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      a*u x^2+‖gradS u x‖^2 ≤ (a*hsSq (V x)+tensorLieEnergy V x)+a*ε := by
    rw [hP]
    have h := tensor_regularizedLength_gradS_sq_le hn hV hε hx
    change ‖gradS u x‖^2 ≤ tensorLieEnergy V x at h
    linarith only [h]
  have hUp : scalarFirstEnergy (h*t) u ≤ a*M+E+a*ε := by
    have hIU : Integrable (fun x => a*u x^2+‖gradS u x‖^2) (round n) :=
      round_integrable_of_continuous (((hu.continuous.pow 2).const_mul a).add ((contDiff_gradS hu).continuous.norm.pow 2))
    have hRef : Integrable (fun x => a*hsSq (V x)+tensorLieEnergy V x) (round n) :=
      (hMi.const_mul _).add hEi
    have hZ := integral_mono_ae hIU (hRef.add (integrable_const (a*ε))) ((round_support n).mono hPoint)
    change scalarFirstEnergy (h*t) u ≤
      (∫ x,(a*hsSq (V x)+tensorLieEnergy V x)+a*ε ∂round n) at hZ
    rw [integral_add hRef (integrable_const _),integral_add (hMi.const_mul a) hEi,integral_const_mul] at hZ
    simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hZ
  have hTrace : (∫ x,u x^2 ∂μ) ≤ B*scalarFirstEnergy (h*t) u :=
    common_restricted_scalar_trace hn hμ hu hD hs ht hh hh₁ hDensity
  have hMain := hLower.trans (hTrace.trans (mul_le_mul_of_nonneg_left hUp hB))
  have hErr : B*a*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < B*a+1 by positivity)]
    nlinarith only [hδ]
  linarith only [hMain,hErr]

end YauGap.Geometry
