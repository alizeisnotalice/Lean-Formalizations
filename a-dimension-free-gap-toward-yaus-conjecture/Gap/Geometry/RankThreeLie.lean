module

public import Gap.Geometry.RankThreeIsometry
public import Gap.Geometry.TensorHeatSmoothGenerator

/-! # Lie differentiation on genuine covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def rankThreeSlotForm (K : End n) (T : RankThree n) :
    Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  let F := rankThreeForm T
  F.comp K.toLinearMap + (F.flip.comp K.toLinearMap).flip +
    LinearMap.mk₂ ℝ (fun a b => (F a b).comp K.toLinearMap)
      (by intro u v w; ext1 z; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
      (by intro r u w; ext1 z; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply])
      (by intro u v w; ext1 z; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
      (by intro r u w; ext1 z; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply])

/-- The infinitesimal action of a planar generator on the three true slots. -/
def rankThreeSlot (K : End n) (T : RankThree n) : RankThree n :=
  rankThreeOfForm (fun a b c => rankThreeSlotForm K T a b c)

theorem rankThreeSlot_pair (K : End n) (T : RankThree n) (a b c : Amb n) :
    rankThreePair (rankThreeSlot K T) a b c = rankThreePair T (K a) b c +
      rankThreePair T a (K b) c + rankThreePair T a b (K c) := by
  have h := rankThreePair_ofForm (rankThreeSlotForm K T) a b c
  change rankThreePair (rankThreeSlot K T) a b c = rankThreeSlotForm K T a b c at h
  rw [h]
  simp only [rankThreeSlotForm,LinearMap.add_apply,LinearMap.flip_apply,LinearMap.comp_apply,
    LinearMap.mk₂_apply,rankThreeForm_apply]
  rfl

/-- Lie differentiation of coefficients and all three covariant slots. -/
def rankThreeLieDerivative (K : End n) (V : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  fderiv ℝ V x (K x) + rankThreeSlot K (V x)

theorem rankThreeLieDerivative_pair (K : End n) (V : Amb n → RankThree n) (x a b c : Amb n) :
    rankThreePair (rankThreeLieDerivative K V x) a b c =
      rankThreePair (fderiv ℝ V x (K x)) a b c + (rankThreePair (V x) (K a) b c +
        rankThreePair (V x) a (K b) c + rankThreePair (V x) a b (K c)) := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  unfold rankThreeLieDerivative
  rw [← hL,map_add,hL,hL,rankThreeSlot_pair]

theorem rankThreeSlot_contDiff (K : End n) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => rankThreeSlot K (V x)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  have he (x : Amb n) : rankThreePair (rankThreeSlot K (V x)) (e i) (e j) (e k) =
      (rankThreeSlot K (V x)).ofLp (i,j,k) := rankThreePair_e _ _ _ _
  change ContDiff ℝ ∞ (fun x => (rankThreeSlot K (V x)).ofLp (i,j,k))
  simp_rw [← he,rankThreeSlot_pair]
  change ContDiff ℝ ∞ (fun x => rankThreePair (V x) (K (e i)) (e j) (e k) +
    rankThreePair (V x) (e i) (K (e j)) (e k) + rankThreePair (V x) (e i) (e j) (K (e k)))
  exact ((rankThreePair_contDiff hV contDiff_const contDiff_const contDiff_const).add
      (rankThreePair_contDiff hV contDiff_const contDiff_const contDiff_const)).add
      (rankThreePair_contDiff hV contDiff_const contDiff_const contDiff_const)

theorem rankThreeLieDerivative_contDiff (K : End n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (rankThreeLieDerivative K V) :=
  ((hV.fderiv_right (by simp)).clm_apply K.contDiff).add (rankThreeSlot_contDiff K hV)

end YauGap.Geometry
