module

public import Gap.Angular.WeakCurlProductRule
public import Gap.Geometry.TensorHeatTaylorPolynomial

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def wedgeTensorSecondLinear (d : Amb n) : End n →ₗ[ℝ] RankThree n where
  toFun T := wedgeRankThree d T
  map_add' T U := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    exact wedgeTensor_add d T U (e i) (e j) (e k)
  map_smul' r T := by
    ext ⟨i,j,k⟩
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    exact wedgeTensor_smul d r T (e i) (e j) (e k)

/-- Fixed L² first wedge slot and smooth output test, represented by
an L² coefficient field in the second tensor slot. -/
def wedgeSecondTest (d : Amb n) (F : RankThree n) : TensorCoordinates n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let b := EuclideanSpace.basisFun (Fin (n+2) × Fin (n+2)) ℝ
  ∑ ij : Fin (n+2) × Fin (n+2),
    ⟪F,wedgeRankThree d (rankOne ℝ (e ij.2) (e ij.1))⟫_ℝ • b ij

theorem wedgeSecondTest_pair (d : Amb n) (F : RankThree n) (T : End n) :
    ⟪tensorCoordinates T,wedgeSecondTest d F⟫_ℝ = ⟪F,wedgeRankThree d T⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let b := EuclideanSpace.basisFun (Fin (n+2) × Fin (n+2)) ℝ
  let U (ij : Fin (n+2) × Fin (n+2)) := rankOne ℝ (e ij.2) (e ij.1)
  let L := wedgeTensorSecondLinear d
  have h := ambient_end_rankOne_resolution T
  change T = ∑ i, ∑ j, ⟪e i,T (e j)⟫_ℝ • rankOne ℝ (e i) (e j) at h
  have he : T = ∑ ij, ⟪e ij.2,T (e ij.1)⟫_ℝ • U ij := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact h
  have hL := congrArg L he
  rw [map_sum] at hL
  simp_rw [map_smul] at hL
  change ⟪tensorCoordinates T,∑ ij,⟪F,L (U ij)⟫_ℝ • b ij⟫_ℝ = ⟪F,L T⟫_ℝ
  rw [hL,inner_sum,inner_sum]
  simp only [real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro ij _
  have hc : ⟪tensorCoordinates T,b ij⟫_ℝ = ⟪e ij.2,T (e ij.1)⟫_ℝ := by
    rw [real_inner_comm (b ij) (tensorCoordinates T),EuclideanSpace.basisFun_inner]
    rfl
  rw [hc,mul_comm]

theorem wedgeSecondTest_memLp {d : Amb n → Amb n} (hd : MemLp d 2 (round n))
    {F : Amb n → RankThree n} (hF : Continuous F) :
    MemLp (fun x ↦ wedgeSecondTest (d x) (F x)) 2 (round n) := by
  let μ := round n
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let b := EuclideanSpace.basisFun (Fin (n+2) × Fin (n+2)) ℝ
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hF.continuousOn
  let C' := max C 0
  have hC' : ∀ᵐ x ∂μ, ‖F x‖ ≤ C' := hC.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  let U (ij : Fin (n+2) × Fin (n+2)) := rankOne ℝ (e ij.2) (e ij.1)
  have hU (ij) : Continuous (wedgeTensorFirstLinear (U ij) : Amb n → RankThree n) :=
    (wedgeTensorFirstLinear (U ij)).continuous_of_finiteDimensional
  have hField (ij) : MemLp (fun x ↦ ⟪F x,wedgeRankThree (d x) (U ij)⟫_ℝ) 2 μ := by
    let B := C'*2*Real.sqrt (hsSq (U ij))
    have hM := hF.aestronglyMeasurable.inner (𝕜 := ℝ) ((hU ij).comp_aestronglyMeasurable hd.aestronglyMeasurable)
    apply (hd.norm.const_mul B).mono' hM
    filter_upwards [hC'] with x hx
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖F x‖*‖wedgeRankThree (d x) (U ij)‖ := abs_real_inner_le_norm _ _
      _ ≤ C'*(2*‖d x‖*Real.sqrt (hsSq (U ij))) :=
        mul_le_mul hx (wedgeRankThree_norm_le _ _) (norm_nonneg _) (le_max_right _ _)
      _ = _ := by unfold B; ring
  change MemLp (fun x ↦ ∑ ij, ⟪F x,wedgeRankThree (d x) (U ij)⟫_ℝ • b ij) 2 μ
  simpa only [Finset.sum_apply,Function.comp_apply,ContinuousLinearMap.toSpanSingleton_apply] using
    (memLp_finsetSum (μ := μ) (p := 2) (Finset.univ : Finset (Fin (n+2) × Fin (n+2))) fun ij _ ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (b ij)).comp_memLp' (hField ij))

end YauGap.Geometry
