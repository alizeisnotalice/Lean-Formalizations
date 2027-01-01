module

public import Gap.Recovery.SkewPolarization
public import Gap.Geometry.CorrectedClassicalDivergence
public import Gap.Geometry.TensorHeatCorrection

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem IsRoundSymmetricTensor.smul {T : Amb n → End n}
    (hT : IsRoundSymmetricTensor T) {q : Amb n → ℝ} (hq : ContDiff ℝ ∞ q) :
    IsRoundSymmetricTensor (fun x => q x • T x) := by
  constructor
  · exact hq.smul hT.smooth
  · intro x hx v
    change ⟪q x • T x v, x⟫_ℝ = 0
    rw [real_inner_smul_left, hT.tangent x hx, mul_zero]
  · intro x hx
    change q x • T x x = 0
    rw [hT.radial x hx, smul_zero]
  · intro x hx u v
    change ⟪q x • T x u, v⟫_ℝ = ⟪u, q x • T x v⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, hT.symmetric x hx]

theorem IsRoundSymmetricTensor.sub {T U : Amb n → End n}
    (hT : IsRoundSymmetricTensor T) (hU : IsRoundSymmetricTensor U) :
    IsRoundSymmetricTensor (fun x => T x - U x) := by
  constructor
  · exact hT.smooth.sub hU.smooth
  · intro x hx v
    change ⟪T x v - U x v, x⟫_ℝ = 0
    rw [inner_sub_left, hT.tangent x hx, hU.tangent x hx, sub_zero]
  · intro x hx
    change T x x - U x x = 0
    rw [hT.radial x hx, hU.radial x hx, sub_zero]
  · intro x hx u v
    change ⟪T x u - U x u, v⟫_ℝ = ⟪u, T x v - U x v⟫_ℝ
    rw [inner_sub_left, inner_sub_right, hT.symmetric x hx, hU.symmetric x hx]

theorem smoothPair_roundTensor {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) : IsRoundSymmetricTensor A := by
  refine ⟨h.2.1, ?_, fun x hx => (h.2.2.2 x hx).2.1.1,
    fun x hx => (h.2.2.2 x hx).2.1.2.1⟩
  intro x hx v
  have hA := (h.2.2.2 x hx).2.1
  rw [hA.2.1, hA.1, inner_zero_right]

theorem smoothPair_roundComplement (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) : IsRoundSymmetricTensor (complement A) := by
  have hp : IsRoundSymmetricTensor proj := ⟨contDiff_proj, fun _ hx => proj_tangent hn hx,
    fun _ hx => proj_position_zero hn hx, fun x _ => proj_inner_swap x⟩
  exact hp.sub (smoothPair_roundTensor h)

theorem proj_eq_self_of_tangent {x v : Amb n} (hv : ⟪v, x⟫_ℝ = 0) : proj x v = v := by
  rw [proj_apply, real_inner_comm v x, hv, zero_smul, smul_zero, sub_zero]

theorem covD_scalar_mul_tangent {u : Amb n → ℝ} {Y : Amb n → Amb n}
    (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y) {x : Amb n}
    (hTan : ⟪Y x, x⟫_ℝ = 0) :
    covD (fun y => u y • Y y) x = u x • covD Y x + (innerSL ℝ (gradS u x)).smulRight (Y x) := by
  have hD := fderiv_smul (hu.differentiable (by simp) x) (hY.differentiable (by simp) x)
  change fderiv ℝ (fun y => u y • Y y) x = _ at hD
  ext1 v
  change proj x (fderiv ℝ (fun y => u y • Y y) x (proj x v)) = _
  rw [hD]
  change proj x (u x • fderiv ℝ Y x (proj x v) + fderiv ℝ u x (proj x v) • Y x) =
    u x • covD Y x v + ⟪gradS u x, v⟫_ℝ • Y x
  have hGrad : ⟪gradS u x, v⟫_ℝ = fderiv ℝ u x (proj x v) := by
    rw [gradS, proj_inner_swap, inner_gradient_left]
  rw [map_add, map_smul, map_smul, proj_eq_self_of_tangent hTan, hGrad]
  rfl

theorem covD_sub_smooth {Y V : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hV : ContDiff ℝ ∞ V)
    (x : Amb n) : covD (fun y => Y y - V y) x = covD Y x - covD V x := by
  have hD := fderiv_sub (hY.differentiable (by simp) x) (hV.differentiable (by simp) x)
  change fderiv ℝ (fun y => Y y - V y) x = _ at hD
  ext1 v
  change proj x (fderiv ℝ (fun y => Y y - V y) x (proj x v)) =
    proj x (fderiv ℝ Y x (proj x v)) - proj x (fderiv ℝ V x (proj x v))
  rw [hD]
  exact map_sub (proj x) _ _

theorem divTensor_sub_smooth {S T : Amb n → End n} (hS : ContDiff ℝ ∞ S) (hT : ContDiff ℝ ∞ T)
    (x : Amb n) : divTensor (fun y => S y - T y) x = divTensor S x - divTensor T x := by
  have hD := fderiv_sub (hS.differentiable (by simp) x) (hT.differentiable (by simp) x)
  change fderiv ℝ (fun y => S y - T y) x = _ at hD
  unfold divTensor
  rw [hD, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let z := proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)
  change proj x ((fderiv ℝ S x z - fderiv ℝ T x z).adjoint z) = _
  rw [map_sub]
  change proj x ((fderiv ℝ S x z).adjoint z - (fderiv ℝ T x z).adjoint z) = _
  exact map_sub (proj x) _ _

theorem divTensor_scalar_mul {u : Amb n → ℝ} {T : Amb n → End n}
    (hu : ContDiff ℝ ∞ u) (hT : IsRoundSymmetricTensor T) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    divTensor (fun y => u y • T y) x = u x • divTensor T x + T x (gradS u x) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P := proj x
  let D := fderiv ℝ T x
  let d := fderiv ℝ u x
  have hD := fderiv_smul (hu.differentiable (by simp) x) (hT.smooth.differentiable (by simp) x)
  change fderiv ℝ (fun y => u y • T y) x = _ at hD
  have hAdj : (T x).adjoint = T x := by
    ext1 v
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, hT.symmetric x hx]
  have hPT (v : Amb n) : P (T x v) = T x v := proj_eq_self_of_tangent (hT.tangent x hx v)
  unfold divTensor
  rw [hD, Finset.smul_sum]
  have hTerm (i : Fin (n+2)) :
      P (((u x • D + d.smulRight (T x)) (P (b i))).adjoint (P (b i))) =
      u x • P ((D (P (b i))).adjoint (P (b i))) + d (P (b i)) • T x (P (b i)) := by
    change P ((u x • D (P (b i)) + d (P (b i)) • T x).adjoint (P (b i))) = _
    simp only [map_add, map_smul, hAdj]
    change P (u x • ((D (P (b i))).adjoint (P (b i))) + d (P (b i)) • T x (P (b i))) = _
    rw [map_add, map_smul, map_smul, hPT]
  change (∑ i, P (((u x • D + d.smulRight (T x)) (P (b i))).adjoint (P (b i)))) =
    (∑ i, u x • P ((D (P (b i))).adjoint (P (b i)))) + T x (gradS u x)
  simp only [hTerm, Finset.sum_add_distrib]
  congr 1
  have hRad : (T x).comp P = T x := comp_proj_of_annihilates (hT.radial x hx)
  have hGrad (i : Fin (n+2)) : d (P (b i)) = ⟪b i, gradS u x⟫_ℝ := by
    change fderiv ℝ u x (proj x (b i)) = _
    rw [← inner_gradient_left, ← proj_inner_swap, real_inner_comm (b i) (proj x (gradient u x))]
    rfl
  have he (i : Fin (n+2)) : d (P (b i)) • T x (P (b i)) =
      T x (⟪b i, gradS u x⟫_ℝ • b i) := by
    rw [hGrad, map_smul]
    rw [show T x (P (b i)) = T x (b i) from DFunLike.congr_fun hRad _]
  simp_rw [he, ← map_sum, b.sum_repr']

theorem tensorPair_round_stressDiv {x : Amb n} {A : Amb n → End n} {Y : Amb n → Amb n}
    (hA : Admissible x (A x)) :
    ⟪tensorCoordinates (A x), tensorCoordinates (covD Y x)⟫_ℝ = stressDivTest A Y x := by
  rw [real_inner_comm (tensorCoordinates (covD Y x)) (tensorCoordinates (A x)),
    tensor_inner_eq_trace _ _ hA.2.1]
  exact trace_covD_stress hA

/-- The smooth density-weighted stress has genuine classical round
divergence zero. The proof tests stationarity against its own divergence. -/
theorem round_stationaryTensor_div {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divTensor (fun y => ρ y • A y) x = 0 := by
  let S : Amb n → End n := fun y => ρ y • A y
  let W := divTensor S
  have hS := (smoothPair_roundTensor h).smul h.1
  have hW : ContDiff ℝ ∞ W := contDiff_divTensor hS.smooth
  have hWT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : ⟪W y, y⟫_ℝ = 0 := divTensor_tangent hn S hy
  have hGreen := divTensor_green hn hS.smooth hW hWT hS.tangent hS.radial hS.symmetric
  have hStat := h.2.2.1.2.2.2.2 W hW hWT
  rw [weighted_integral_eq_mul h] at hStat
  have hEq : (fun y => ⟪tensorCoordinates (S y), tensorCoordinates (covD W y)⟫_ℝ) =ᵐ[round n]
      fun y => ρ y * stressDivTest A W y := by
    apply (round_support n).mono
    intro y hy
    change ⟪tensorCoordinates (ρ y • A y), tensorCoordinates (covD W y)⟫_ℝ = _
    rw [map_smul, real_inner_smul_left, tensorPair_round_stressDiv (h.2.2.2 y hy).2.1]
  rw [integral_congr_ae hEq, hStat] at hGreen
  have hZero : (∫ y, ‖W y‖ ^ 2 ∂round n) = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact neg_eq_zero.mp hGreen.symm
  have hAe := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg ‖W y‖)
    (round_integrable_of_continuous (hW.continuous.norm.pow 2))).mp hZero
  by_contra hne
  have hOp : IsOpen {y | ‖W y‖ ^ 2 ≠ 0} :=
    (isClosed_singleton.preimage (hW.continuous.norm.pow 2)).isOpen_compl
  exact (round_open_pos hn hx hOp (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).ne'
    (ae_iff.mp hAe)

end YauGap.Recovery
