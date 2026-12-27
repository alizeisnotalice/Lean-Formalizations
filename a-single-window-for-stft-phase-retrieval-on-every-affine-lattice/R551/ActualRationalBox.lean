module
public import R551.ActualSampleError
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

abbrev BoxOp (d : ℕ) := AffineCoords d →L[ℝ] AffineSpace d
abbrev BoxIndex (d : ℕ) := (Fin d ⊕ Fin d) × Fin (2*d)

def boxMatrix (d : ℕ) : (AffineCoords d →ₗ[ℝ] AffineSpace d) ≃ₗ[ℝ]
    Matrix (Fin d ⊕ Fin d) (Fin (2*d)) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin (2*d)))
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)

def boxFlatten (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin (2*d)) ℝ ≃ₗ[ℝ]
    (BoxIndex d→ℝ) where
  toFun A i := A i.1 i.2
  invFun a := Matrix.of fun j k=>a (j,k)
  left_inv A := by ext i j; rfl
  right_inv a := by funext i; cases i; rfl
  map_add' A B := rfl
  map_smul' c A := rfl

def boxCoordLinear (d : ℕ) : BoxOp d ≃ₗ[ℝ] (BoxIndex d → ℝ) :=
  LinearMap.toContinuousLinearMap.symm.trans ((boxMatrix d).trans (boxFlatten d))

def boxCoord (d : ℕ) : BoxOp d ≃L[ℝ] (BoxIndex d → ℝ) :=
  (boxCoordLinear d).toContinuousLinearEquiv

structure RationalBox (d : ℕ) where
  center : BoxIndex d → ℚ
  width : BoxIndex d → ℚ
  positive : ∀ i, 0 < width i

def RationalBox.centerOp {d : ℕ} (J : RationalBox d) : BoxOp d :=
  (boxCoord d).symm fun i => (J.center i : ℝ)

def RationalBox.carrier {d : ℕ} (J : RationalBox d) : Set (BoxOp d) :=
  {A | ∀ i, |boxCoord d A i-(J.center i:ℝ)| ≤ (J.width i:ℝ)}

def RationalBox.delta {d : ℕ} (J : RationalBox d) : ℝ :=
  2*‖(boxCoord d).symm.toContinuousLinearMap‖*∑ i, (J.width i:ℝ)

theorem RationalBox.delta_nonneg {d : ℕ} (J : RationalBox d) : 0≤J.delta := by
  unfold delta
  exact mul_nonneg (mul_nonneg (by norm_num) (show 0≤‖(boxCoord d).symm.toContinuousLinearMap‖ from ContinuousLinearMap.opNorm_nonneg _))
    (Finset.sum_nonneg fun i _=>by exact_mod_cast (J.positive i).le)

theorem RationalBox.center_mem {d : ℕ} (J : RationalBox d) : J.centerOp∈J.carrier := by
  intro i
  rw [centerOp,ContinuousLinearEquiv.apply_symm_apply,sub_self,abs_zero]
  exact_mod_cast (J.positive i).le

theorem RationalBox.dist_center {d : ℕ} (J : RationalBox d) {A : BoxOp d}
    (h : A∈J.carrier) : dist A J.centerOp≤J.delta := by
  classical
  rw [dist_eq_norm,centerOp]
  have hA : A=(boxCoord d).symm (boxCoord d A) := ((boxCoord d).symm_apply_apply A).symm
  conv_lhs => rw [hA]
  rw [←map_sub]
  have hh : ‖boxCoord d A-(fun i => (J.center i:ℝ))‖≤∑ i, (J.width i:ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>by exact_mod_cast (J.positive i).le)]
    intro i
    exact (h i).trans (Finset.single_le_sum (f:=fun j=>(J.width j:ℝ)) (fun j _=>by exact_mod_cast (J.positive j).le) (Finset.mem_univ i))
  have hb := (boxCoord d).symm.toContinuousLinearMap.le_opNorm
    (boxCoord d A-fun i => (J.center i:ℝ))
  have hs := mul_le_mul_of_nonneg_left hh (norm_nonneg (boxCoord d).symm.toContinuousLinearMap)
  change ‖(boxCoord d).symm (boxCoord d A-fun i => (J.center i:ℝ))‖≤_
  unfold delta
  have hb' : ‖(boxCoord d).symm (boxCoord d A-fun i => (J.center i:ℝ))‖ ≤
      ‖(boxCoord d).symm.toContinuousLinearMap‖*∑ i,(J.width i:ℝ) := hb.trans hs
  nlinarith [mul_nonneg (norm_nonneg (boxCoord d).symm.toContinuousLinearMap)
    (Finset.sum_nonneg (fun i (_ : i∈Finset.univ)=>show 0 ≤ (J.width i:ℝ) by exact_mod_cast (J.positive i).le))]

theorem RationalBox.isClosed {d : ℕ} (J : RationalBox d) : IsClosed J.carrier := by
  have he : J.carrier = ⋂ i, {A : BoxOp d | |boxCoord d A i-(J.center i:ℝ)| ≤ (J.width i:ℝ)} := by ext A; simp [carrier]
  rw [he]
  exact isClosed_iInter fun i=>isClosed_le (((continuous_apply i).comp (boxCoord d).continuous).sub continuous_const).abs continuous_const

theorem RationalBox.isCompact {d : ℕ} (J : RationalBox d) : IsCompact J.carrier :=
  (isCompact_closedBall J.centerOp J.delta).of_isClosed_subset J.isClosed
    (fun _ h=>J.dist_center h)

theorem RationalBox.dist_le {d : ℕ} (J : RationalBox d) {A B : BoxOp d}
    (hA : A∈J.carrier) (hB : B∈J.carrier) : dist A B≤2*J.delta := by
  have h := dist_triangle A J.centerOp B
  rw [dist_comm J.centerOp B] at h
  linarith [J.dist_center hA,J.dist_center hB]

theorem RationalBox.mem_interior {d : ℕ} (J : RationalBox d) {A : BoxOp d}
    (h : ∀ i, |boxCoord d A i-(J.center i:ℝ)| < (J.width i:ℝ)) :
    A∈interior J.carrier := by
  let S := ⋂ i, {A : BoxOp d | |boxCoord d A i-(J.center i:ℝ)| < (J.width i:ℝ)}
  have hs : IsOpen S := isOpen_iInter_of_finite fun i=>
    isOpen_lt (((continuous_apply i).comp (boxCoord d).continuous).sub continuous_const).abs continuous_const
  have hsub : S⊆J.carrier := by
    intro B hB i
    have hi : |boxCoord d B i-(J.center i:ℝ)| < (J.width i:ℝ) := mem_iInter.mp hB i
    exact hi.le
  exact interior_maximal hsub hs (mem_iInter.mpr h)

end R551
