module

public import Gap.Geometry.RankThreeRotationHeat
public import Gap.Geometry.TensorGradientRotation
public import Gap.Angular.TensorBochner

/-! # The covariant curl of a two-tensor under its genuine rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

set_option maxHeartbeats 750000

variable {n : ℕ}

/-- The true covariant derivative in its three actual ambient slots. -/
def covariantRankThree (V : Amb n → End n) (x : Amb n) : RankThree n :=
  rankThreeOfForm (fun a b c => ⟪b,covDTensor V x a c⟫_ℝ)

theorem covariantRankThree_pair (V : Amb n → End n) (x a b c : Amb n) :
    rankThreePair (covariantRankThree V x) a b c = ⟪b,covDTensor V x a c⟫_ℝ := by
  let A := covDTensorLinear V x
  let F : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => (innerSL ℝ b).toLinearMap.comp (A a).toLinearMap)
      (by
        intro u v w
        ext1 z
        change ⟪w,A (u+v) z⟫_ℝ = ⟪w,A u z⟫_ℝ + ⟪w,A v z⟫_ℝ
        rw [map_add]
        exact inner_add_right w (A u z) (A v z))
      (by
        intro r u v
        ext1 z
        change ⟪v,A (r • u) z⟫_ℝ = r • ⟪v,A u z⟫_ℝ
        rw [map_smul]
        exact real_inner_smul_right v (A u z) r)
      (by
        intro a u v
        ext1 z
        change ⟪u+v,A a z⟫_ℝ = ⟪u,A a z⟫_ℝ + ⟪v,A a z⟫_ℝ
        rw [inner_add_left])
      (by
        intro r a u
        ext1 z
        change ⟪r • u,A a z⟫_ℝ = r • ⟪u,A a z⟫_ℝ
        rw [real_inner_smul_left,smul_eq_mul])
  exact rankThreePair_ofForm F a b c

theorem covariantRankThree_contDiff {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (covariantRankThree V) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  change ContDiff ℝ ∞ (fun x => ⟪e j,covDTensor V x (e i) (e k)⟫_ℝ)
  exact (contDiff_const (c := e j)).inner ℝ
    ((covDTensor_contDiff hV (contDiff_const (c := e i))).clm_apply contDiff_const)

theorem covariantRankThree_tangent (hn : 0 < n) (V : Amb n → End n) :
    TangentRankThree (covariantRankThree V) := by
  intro x hx
  refine ⟨?_,?_,?_⟩
  · intro b c
    rw [covariantRankThree_pair]
    change ⟪b,proj x (fderiv ℝ V x (proj x x) (proj x c))⟫_ℝ = _
    rw [proj_position_zero hn hx,map_zero]
    simp
  · intro a c
    rw [covariantRankThree_pair]
    change ⟪x,proj x (fderiv ℝ V x (proj x a) (proj x c))⟫_ℝ = _
    rw [← proj_inner_swap,proj_position_zero hn hx,inner_zero_left]
  · intro a b
    rw [covariantRankThree_pair]
    change ⟪b,proj x (fderiv ℝ V x (proj x a) (proj x x))⟫_ℝ = _
    rw [proj_position_zero hn hx,map_zero,map_zero,inner_zero_right]

theorem covariantRankThree_rotate (g : TensorRotationGroup n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    covariantRankThree (rotateTensor g V) x = rotateRankThree g (covariantRankThree V) x := by
  apply rankThree_ext
  intro a b c
  rw [covariantRankThree_pair,rankThreePair_rotate,covariantRankThree_pair,
    covDTensor_rotateTensor g hV,rotateTensor_pair]

/-- Antisymmetrize the true derivative slot and the first tensor slot. -/
def rankThreeSwap12 : RankThree n →L[ℝ] RankThree n :=
  let L : RankThree n →ₗ[ℝ] RankThree n :=
    { toFun := fun T => rankThreeOfForm (fun a b c => rankThreePair T b a c)
      map_add' := by
        intro V W
        ext ⟨i,j,k⟩
        let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
        obtain ⟨L,hL⟩ := rankThreePair_linear_const (e j) (e i) (e k)
        change rankThreePair (V+W) (e j) (e i) (e k) =
          rankThreePair V (e j) (e i) (e k) + rankThreePair W (e j) (e i) (e k)
        simp_rw [← hL]
        exact map_add L _ _
      map_smul' := by
        intro a V
        ext ⟨i,j,k⟩
        let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
        obtain ⟨L,hL⟩ := rankThreePair_linear_const (e j) (e i) (e k)
        change rankThreePair (a • V) (e j) (e i) (e k) =
          a • rankThreePair V (e j) (e i) (e k)
        simp_rw [← hL]
        exact map_smul L _ _ }
  L.toContinuousLinearMap

theorem rankThreeSwap12_pair (T : RankThree n) (a b c : Amb n) :
    rankThreePair (rankThreeSwap12 (n := n) T) a b c = rankThreePair T b a c :=
  rankThreePair_ofForm (rankThreeForm T).flip a b c

def roundCurlRankThree (V : Amb n → End n) (x : Amb n) : RankThree n :=
  covariantRankThree V x - rankThreeSwap12 (covariantRankThree V x)

theorem covariantRankThree_tensorRotationHeat (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    covariantRankThree (tensorRotationHeat hn t V) x =
      rankThreeRotationHeat hn t (covariantRankThree V) x := by
  let μ := tensorHeatLaw n hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  apply rankThree_ext
  intro a b c
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  let K : End n →L[ℝ] ℝ := (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ (Amb n) c)
  let F := fun g : TensorRotationGroup n =>
    rotateTensor g (fun y => covDTensor V y ((g : End n) a)) x
  let G := fun g : TensorRotationGroup n => rotateRankThree g (covariantRankThree V) x
  have hF : Integrable F μ := (continuous_tensorGradient_rotation hV x a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCont : Continuous G := rotateRankThree_continuous (covariantRankThree_contDiff hV) x
  have hG : Integrable G μ := hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [covariantRankThree_pair, covDTensor_tensorRotationHeat hn t hV, ← hL]
  change K (∫ g, F g ∂μ) = L (∫ g, G g ∂μ)
  rw [← K.integral_comp_comm hF, ← L.integral_comp_comm hG]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change K (F g) = L (G g)
  rw [hL]
  change ⟪b,F g c⟫_ℝ = rankThreePair (rotateRankThree g (covariantRankThree V) x) a b c
  rw [← covariantRankThree_rotate g hV, covariantRankThree_pair,
    covDTensor_rotateTensor g hV]

theorem rankThreeSwap12_rotate (g : TensorRotationGroup n) (V : Amb n → RankThree n) (x : Amb n) :
    rankThreeSwap12 (rotateRankThree g V x) =
      rotateRankThree g (fun y => rankThreeSwap12 (V y)) x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreeSwap12_pair,rankThreePair_rotate,rankThreePair_rotate,rankThreeSwap12_pair]

theorem rankThreeSwap12_rotationHeat (hn : 0 < n) (t : NNReal)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeSwap12 (rankThreeRotationHeat hn t V x) =
      rankThreeRotationHeat hn t (fun y => rankThreeSwap12 (V y)) x := by
  let μ := tensorHeatLaw n hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have hC : Continuous (fun g : TensorRotationGroup n => rotateRankThree g V x) :=
    rotateRankThree_continuous hV x
  have hi : Integrable (fun g : TensorRotationGroup n => rotateRankThree g V x) μ :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold rankThreeRotationHeat
  rw [← rankThreeSwap12.integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun g => rankThreeSwap12_rotate g V x)

theorem roundCurlRankThree_contDiff {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (roundCurlRankThree V) :=
  (covariantRankThree_contDiff hV).sub
    (rankThreeSwap12.contDiff.comp (covariantRankThree_contDiff hV))

theorem roundCurlRankThree_rotationHeat (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    roundCurlRankThree (tensorRotationHeat hn t V) x =
      rankThreeRotationHeat hn t (roundCurlRankThree V) x := by
  let μ := tensorHeatLaw n hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let R := covariantRankThree V
  let S := fun y => rankThreeSwap12 (R y)
  have hR : ContDiff ℝ ∞ R := covariantRankThree_contDiff hV
  have hS : ContDiff ℝ ∞ S := rankThreeSwap12.contDiff.comp hR
  have hi (U : Amb n → RankThree n) (hU : ContDiff ℝ ∞ U) :
      Integrable (fun g : TensorRotationGroup n => rotateRankThree g U x) μ :=
    (rotateRankThree_continuous hU x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold roundCurlRankThree
  rw [covariantRankThree_tensorRotationHeat hn t hV, rankThreeSwap12_rotationHeat hn t hR]
  change (∫ g, rotateRankThree g R x ∂μ) - (∫ g, rotateRankThree g S x ∂μ) =
    ∫ g : TensorRotationGroup n, rotateRankThree g (fun y => R y-S y) x ∂μ
  have hEq (g : TensorRotationGroup n) : rotateRankThree g (fun y => R y-S y) x =
      rotateRankThree g R x-rotateRankThree g S x := (rankThreePullback (g : End n)).map_sub _ _
  simp_rw [hEq]
  exact (integral_sub (hi R hR) (hi S hS)).symm

end YauGap.Geometry
