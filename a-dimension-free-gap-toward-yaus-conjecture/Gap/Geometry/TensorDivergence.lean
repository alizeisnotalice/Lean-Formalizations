module

public import Gap.Geometry.CorrectedDivergence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Classical divergence versus the weak divergence of a tangent tensor -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- Tangential divergence of the covariant tensor `(u,v) ↦ ⟪u,Tv⟫`. -/
def divTensor (T : Amb n → End n) (x : Amb n) : Amb n :=
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  ∑ i, proj x ((fderiv ℝ T x (proj x (b i))).adjoint (proj x (b i)))

theorem contDiff_divTensor {T : Amb n → End n} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (divTensor T) := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let U := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv
  have hD := hT.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  unfold divTensor
  refine ContDiff.sum (s := Finset.univ) fun i _ => ?_
  have hP := contDiff_proj.clm_apply (contDiff_const (c := b i))
  have hL := U.contDiff.comp (hD.clm_apply hP)
  exact contDiff_proj.clm_apply (hL.clm_apply hP)

theorem divTensor_tangent (hn : 0 < n) (T : Amb n → End n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ⟪divTensor T x, x⟫_ℝ = 0 := by
  simp only [divTensor, sum_inner, proj_tangent hn hx, Finset.sum_const_zero]

private theorem proj_comp_of_range_tangent {x : Amb n} {L : End n}
    (hL : ∀ u, ⟪L u, x⟫_ℝ = 0) : (proj x).comp L = L := by
  ext1 u
  change proj x (L u) = L u
  rw [proj_apply, real_inner_comm (L u) x, hL, zero_smul, smul_zero, sub_zero]

theorem divS_tensor_apply (hn : 0 < n) {T : Amb n → End n} {Y : Amb n → Amb n}
    (hT : ContDiff ℝ ∞ T) (hY : ContDiff ℝ ∞ Y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (ht : ⟪Y x, x⟫_ℝ = 0)
    (hTtan : ∀ u, ⟪T x u, x⟫_ℝ = 0) (hTr : T x x = 0)
    (hSym : ∀ u v, ⟪T x u, v⟫_ℝ = ⟪u, T x v⟫_ℝ) :
    divS (fun z => T z (Y z)) x =
      ⟪divTensor T x, Y x⟫_ℝ + ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ := by
  let P := proj x
  let D := fderiv ℝ T x
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hD := fderiv_clm_apply (hT.differentiable (by simp) x) (hY.differentiable (by simp) x)
  have hYp : P (Y x) = Y x := by
    change proj x (Y x) = Y x
    rw [proj_apply, real_inner_comm (Y x) x, ht, zero_smul, smul_zero, sub_zero]
  have hCT : P.comp (T x) = T x := proj_comp_of_range_tangent hTtan
  have hTC : (T x).comp P = T x := comp_proj_of_annihilates hTr
  have hpair : ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ =
      ∑ i, ⟪b i, P (T x (fderiv ℝ Y x (P (b i))))⟫_ℝ := by
    rw [real_inner_comm (tensorCoordinates (covD Y x)) (tensorCoordinates (T x)),
      tensor_inner_eq_trace _ _ hSym, trace_in_orthonormal_basis b]
    apply Finset.sum_congr rfl
    intro i hi
    change ⟪b i, T x (P (fderiv ℝ Y x (P (b i))))⟫_ℝ = _
    rw [show T x (P (fderiv ℝ Y x (P (b i)))) = T x (fderiv ℝ Y x (P (b i))) from
      DFunLike.congr_fun hTC _,
      show P (T x (fderiv ℝ Y x (P (b i)))) = T x (fderiv ℝ Y x (P (b i))) from
        DFunLike.congr_fun hCT _]
  rw [divS, trace_in_orthonormal_basis b, divTensor, sum_inner, hpair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let u := b i
  change ⟪u, P (fderiv ℝ (fun z => T z (Y z)) x (P u))⟫_ℝ =
    ⟪P ((D (P u)).adjoint (P u)), Y x⟫_ℝ + ⟪u, P (T x (fderiv ℝ Y x (P u)))⟫_ℝ
  rw [hD]
  change ⟪u, P (T x (fderiv ℝ Y x (P u)) + (D (P u)) (Y x))⟫_ℝ = _
  rw [map_add, inner_add_right, ← proj_inner_swap x u ((D (P u)) (Y x)),
    proj_inner_swap x ((D (P u)).adjoint (P u)) (Y x), hYp,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- The classical covariant divergence and the distributional divergence
agree for every smooth tangent symmetric tensor. -/
theorem divTensor_green (hn : 0 < n) {T : Amb n → End n} {Y : Amb n → Amb n}
    (hT : ContDiff ℝ ∞ T) (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0)
    (hTTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ u, ⟪T x u, x⟫_ℝ = 0)
    (hTRad : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → T x x = 0)
    (hSym : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪T x u, v⟫_ℝ = ⟪u, T x v⟫_ℝ) :
    (∫ x, ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ ∂round n) =
      -(∫ x, ⟪divTensor T x, Y x⟫_ℝ ∂round n) := by
  have hRound := isotropic_round_stress hn
  have hs := integral_divS_eq_zero hn (hT.clm_apply hY) (fun x hx => hTTan x hx _)
  have heq : (fun x => divS (fun z => T z (Y z)) x) =ᵐ[round n]
      fun x => ⟪divTensor T x, Y x⟫_ℝ + ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ :=
    (round_support n).mono fun x hx =>
      divS_tensor_apply hn hT hY hx (hTan x hx) (hTTan x hx) (hTRad x hx) (hSym x hx)
  have hC : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hi : Integrable (fun x => ⟪divTensor T x, Y x⟫_ℝ) (round n) :=
    hRound.integrable ((contDiff_divTensor hT).continuous.inner hY.continuous)
  have hj : Integrable (fun x => ⟪tensorCoordinates (T x), tensorCoordinates (covD Y x)⟫_ℝ) (round n) :=
    hRound.integrable ((hC.comp hT.continuous).inner (hC.comp (contDiff_covD hY).continuous))
  rw [integral_congr_ae heq, integral_add hi hj] at hs
  exact eq_neg_of_add_eq_zero_right hs

end YauGap.Geometry
