module
public import Gap.Core.Smoothing.Testing

/-! # The regularized matrix measure annihilates all smooth tangent variations -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace YauGap.Smoothing
variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {Y : Amb n → Amb n}

def divProbe (Y : Amb n → Amb n) (x : Amb n) : End n →L[ℝ] ℝ :=
  (tr n).comp ((ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)).flip (fderiv ℝ Y x))

theorem divProbe_eq (Y : Amb n → Amb n) (x : Amb n) (T : End n) :
    divProbe Y x T = tr n (T.comp (fderiv ℝ Y x)) := rfl

theorem continuous_divProbe (hY : ContDiff ℝ ∞ Y) : Continuous (divProbe Y) :=
  continuous_const.clm_comp
    ((ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)).flip.continuous.comp
      (hY.fderiv_right (by simp) : ContDiff ℝ ∞ _).continuous)

def back (U : Orth n) (Y : Amb n → Amb n) := op U⁻¹ ∘ Y ∘ op U

theorem smooth_back (U : Orth n) (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (back U Y) :=
  (op U⁻¹).contDiff.comp (hY.comp (op U).contDiff)

theorem tangent_back (U : Orth n)
    (ht : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) :
    ∀ x, ‖x‖ = Real.sqrt n → ⟪back U Y x, x⟫_ℝ = 0 := by
  intro x hx
  change ⟪op U⁻¹ (Y (op U x)), x⟫_ℝ = _
  rw [← op_inner U, op_apply_inv, ht _ ((op_norm U _).trans hx)]

theorem deriv_back (U : Orth n) (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    fderiv ℝ (back U Y) x = (op U⁻¹).comp ((fderiv ℝ Y (op U x)).comp (op U)) := by
  have hd := (hY.differentiable (by simp) (op U x)).hasFDerivAt
  exact ((op U⁻¹).hasFDerivAt.comp x (hd.comp x (op U).hasFDerivAt)).fderiv

theorem divProbe_push (U : Orth n) (hY : ContDiff ℝ ∞ Y) (x : Amb n) (T : End n) :
    divProbe Y (op U x) (push (op U) T) = divProbe (back U Y) x T := by
  rw [divProbe_eq, divProbe_eq, deriv_back U hY, ← trace_push U (T.comp _)]
  congr 1
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, push_apply, op_apply_inv]

theorem alongTensor_div (h : IsStress τ A) (hY : ContDiff ℝ ∞ Y)
    (ht : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) (U : Orth n) :
    alongTensor τ A (divProbe Y) U = 0 := by
  simp only [alongTensor, divProbe_push U hY]
  exact h.2.2.2.2 _ (smooth_back U hY) (tangent_back U ht)

theorem raw_stationary (hn : 0 < n) (h : IsStress τ A) (k : ℕ)
    (hY : ContDiff ℝ ∞ Y) (ht : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) :
    (∫ y, divProbe Y y (rawTensor τ A k y) ∂round n) = 0 := by
  rw [rawTensor_test hn h k (continuous_divProbe hY)]
  simp only [alongTensor_div h hY ht, mul_zero, integral_zero]

end YauGap.Smoothing
