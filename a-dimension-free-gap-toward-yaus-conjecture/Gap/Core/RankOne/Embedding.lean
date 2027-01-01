module
public import Gap.Selection.RankThreeDualHeat
public import Gap.Geometry.RankThreeLiePath

/-! # An isometric realization of vector fields in covariant three-tensors -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def metricLift (z : Amb n) : RankThree n := rankThreeOfForm fun a b c =>
  ⟪z,a⟫_ℝ * ⟪b,c⟫_ℝ

theorem metricLift_pair (z a b c : Amb n) :
    rankThreePair (metricLift z) a b c = ⟪z,a⟫_ℝ*⟪b,c⟫_ℝ :=
  rankThreePair_ofForm ((innerₗ (Amb n) z).smulRight (innerₗ (Amb n))) a b c

def metricLinear (n : ℕ) : Amb n →ₗ[ℝ] RankThree n where
  toFun := metricLift
  map_add' := by
    intro x y
    apply rankThree_ext
    intro a b c
    obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
    rw [← hL (_+_),map_add,hL,hL]
    simp only [metricLift_pair,inner_add_left,add_mul]
  map_smul' := by
    intro r x
    apply rankThree_ext
    intro a b c
    obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
    rw [← hL (_ • _),map_smul,hL,RingHom.id_apply,smul_eq_mul]
    simp only [metricLift_pair,real_inner_smul_left,mul_assoc]

theorem metricLift_sq (z : Amb n) :
    ‖metricLift z‖^2 = ((n:ℝ)+2)*‖z‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [rankThreeSq_eq_basis _ e e e]
  have hinner (i j : Fin (n+2)) :
      (∑ k, (⟪z,e i⟫_ℝ * ⟪e j,e k⟫_ℝ)^2) = ⟪z,e i⟫_ℝ^2 := by
    simp_rw [mul_pow,← Finset.mul_sum,e.sum_sq_inner_left,e.norm_eq_one,one_pow,mul_one]
  simp_rw [metricLift_pair,hinner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,e.sum_sq_inner_left]
  push_cast
  rfl

def embed (n : ℕ) : Amb n →ₗᵢ[ℝ] RankThree n where
  toLinearMap := (Real.sqrt ((n:ℝ)+2))⁻¹ • metricLinear n
  norm_map' := by
    intro z
    change ‖(Real.sqrt ((n:ℝ)+2))⁻¹ • metricLift z‖ = ‖z‖
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((n:ℝ)+2))⁻¹)]
    have he : ‖metricLift z‖ = Real.sqrt ((n:ℝ)+2)*‖z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (metricLift z)),metricLift_sq,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg z)]
    rw [he,inv_mul_cancel_left₀ (by positivity : Real.sqrt ((n:ℝ)+2) ≠ 0)]

theorem embed_pair (z a b c : Amb n) :
    rankThreePair (embed n z) a b c =
      (Real.sqrt ((n:ℝ)+2))⁻¹ * (⟪z,a⟫_ℝ * ⟪b,c⟫_ℝ) := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  change rankThreePair ((Real.sqrt ((n:ℝ)+2))⁻¹ • metricLift z) a b c = _
  rw [← hL,map_smul,hL,metricLift_pair,smul_eq_mul]

end YauGap.RankOne
