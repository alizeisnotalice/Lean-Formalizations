module

public import Gap.Core.Round
public import Gap.Angular.TensorCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.Mul

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Ambient skew generator of rotations in a coordinate plane. The arguments
can be scaled to give the paper's radius normalization. -/
noncomputable def planeKilling (u v : H) : H →L[ℝ] H :=
  rankOne ℝ v u - rankOne ℝ u v

theorem planeKilling_apply (u v x : H) :
    planeKilling u v x = ⟪u, x⟫ • v - ⟪v, x⟫ • u := rfl

theorem planeKilling_tangent (u v x : H) : ⟪planeKilling u v x, x⟫ = 0 := by
  rw [planeKilling_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left, mul_comm]
  exact sub_self _

/-- Pairing the bivector with a coordinate 2-plane is the corresponding
directional derivative in the skew rotation field. -/
theorem bivector_coordinate (x w u v : H) :
    ⟪bivector x w, bivector u v⟫ = ⟪planeKilling u v x, w⟫ := by
  rw [inner_bivector_bivector, planeKilling_apply, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm u x, real_inner_comm v x, real_inner_comm v w,
    real_inner_comm u w]

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem trace_comp_planeKilling {A₀ : End n}
    (hA : ∀ w z, ⟪A₀ w, z⟫ = ⟪w, A₀ z⟫) (u v : Amb n) :
    LinearMap.trace ℝ (Amb n) (A₀.comp (planeKilling u v)).toLinearMap = 0 := by
  have h :
      (A₀.comp (planeKilling u v)).toLinearMap =
        (rankOne ℝ (A₀ v) u).toLinearMap - (rankOne ℝ (A₀ u) v).toLinearMap := by
    apply LinearMap.ext
    intro z
    change A₀ (planeKilling u v z) = rankOne ℝ (A₀ v) u z - rankOne ℝ (A₀ u) v z
    simp [planeKilling_apply, rankOne_apply]
  rw [h, map_sub, trace_rankOne, trace_rankOne, ← hA u v, real_inner_comm (A₀ u) v]
  exact sub_self _

theorem stressDivTest_smulKilling
    {ϕ : Amb n → ℝ} {x : Amb n} (hϕ : DifferentiableAt ℝ ϕ x)
    (hA : ∀ w z, ⟪A x w, z⟫ = ⟪w, A x z⟫) (u v : Amb n) :
    stressDivTest A (fun y ↦ ϕ y • planeKilling u v y) x =
      (fderiv ℝ ϕ x) (A x (planeKilling u v x)) := by
  let K := planeKilling u v
  have hK : HasFDerivAt (fun y ↦ K y) K x := K.hasFDerivAt
  have hsc : fderiv ℝ (fun y ↦ ϕ y • planeKilling u v y) x =
      ϕ x • K + (fderiv ℝ ϕ x).smulRight (K x) := (hϕ.hasFDerivAt.smul hK).fderiv
  unfold stressDivTest
  rw [hsc]
  have he :
      ((A x).comp (ϕ x • K + (fderiv ℝ ϕ x).smulRight (K x))).toLinearMap =
        ϕ x • ((A x).comp K).toLinearMap +
          (fderiv ℝ ϕ x).toLinearMap.smulRight (A x (K x)) := by
    apply LinearMap.ext
    intro z
    change A x (ϕ x • K z + (fderiv ℝ ϕ x z) • K x) =
      ϕ x • A x (K z) + (fderiv ℝ ϕ x z) • A x (K x)
    simp
  have htrace : LinearMap.trace ℝ (Amb n) ((A x).comp K).toLinearMap = 0 :=
    trace_comp_planeKilling hA u v
  rw [he, map_add, map_smul, htrace,
    LinearMap.trace_smulRight, smul_zero, zero_add]
  rfl

/-- Stationarity tested against a scalar multiple of a coordinate Killing
field. This is the exact integration by parts in the tangent-stress term
of the Killing decomposition. -/
theorem stationary_Killing_IBP (h : IsStress τ A) (u v : Amb n) {F K : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K)
    (hiF : Integrable (fun y ↦ K y * fderiv ℝ F y (A y (planeKilling u v y))) τ)
    (hiK : Integrable (fun y ↦ F y * fderiv ℝ K y (A y (planeKilling u v y))) τ) :
    (∫ y, F y * fderiv ℝ K y (A y (planeKilling u v y)) ∂τ) =
      -(∫ y, K y * fderiv ℝ F y (A y (planeKilling u v y)) ∂τ) := by
  let test : Amb n → Amb n := fun y ↦ (F y * K y) • planeKilling u v y
  have hsmooth : ContDiff ℝ ∞ test := (hF.mul hK).smul (planeKilling u v).contDiff
  have htan (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : ⟪test x, x⟫ = 0 := by
    simp only [test, real_inner_smul_left, planeKilling_tangent, mul_zero]
  have hstat := h.2.2.2.2 test hsmooth htan
  have hEq :
      (∫ x, stressDivTest A test x ∂τ) = ∫ x,
        K x * fderiv ℝ F x (A x (planeKilling u v x)) +
        F x * fderiv ℝ K x (A x (planeKilling u v x)) ∂τ := by
    apply integral_congr_ae
    filter_upwards [h.2.2.2.1] with x hx
    rw [stressDivTest_smulKilling (hF.mul hK |>.differentiable (by simp) x) hx.2.1,
      fderiv_fun_mul (hF.differentiable (by simp) x) (hK.differentiable (by simp) x)]
    change F x * fderiv ℝ K x (A x (planeKilling u v x)) +
      K x * fderiv ℝ F x (A x (planeKilling u v x)) = _
    exact add_comm _ _
  rw [hEq, integral_add hiF hiK] at hstat
  linarith only [hstat]

end YauGap
