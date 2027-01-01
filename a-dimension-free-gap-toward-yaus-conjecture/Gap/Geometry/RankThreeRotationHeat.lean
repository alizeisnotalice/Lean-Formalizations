module

public import Gap.Geometry.RankThreeTensors

/-! # The actual compact rotation law on genuine covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

set_option maxHeartbeats 750000

variable {n : ℕ}

theorem rankThreePair_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → RankThree n} {a b c : E → Amb n}
    (hT : ContDiff ℝ ∞ T) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun y => rankThreePair (T y) (a y) (b y) (c y)) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold rankThreePair
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_
  have h : ContDiff ℝ ∞ (fun y => (T y).ofLp (i,j,k)) :=
    (contDiff_euclidean.mp hT) (i,j,k)
  exact (((h.mul ((contDiff_const (c := e i)).inner ℝ ha)).mul
    ((contDiff_const (c := e j)).inner ℝ hb)).mul ((contDiff_const (c := e k)).inner ℝ hc))

private def precomposeRankThreeForm
    (F : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ) (A : End n) :
    Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (F (A u) (A v)).comp A.toLinearMap)
    (by intro u v w; ext1 z; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
    (by intro a u v; ext1 z; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply])
    (by intro u v w; ext1 z; simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply])
    (by intro a u v; ext1 z; simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply])

/-- Pull back the three covariant slots along an ambient endomorphism. -/
def rankThreePullback (A : End n) : RankThree n →L[ℝ] RankThree n :=
  let L : RankThree n →ₗ[ℝ] RankThree n :=
    { toFun := fun T => rankThreeOfForm (fun u v w => rankThreePair T (A u) (A v) (A w))
      map_add' := by
        intro V W
        ext ⟨i,j,k⟩
        let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
        obtain ⟨L,hL⟩ := rankThreePair_linear_const (A (e i)) (A (e j)) (A (e k))
        change rankThreePair (V+W) (A (e i)) (A (e j)) (A (e k)) =
          rankThreePair V (A (e i)) (A (e j)) (A (e k)) + rankThreePair W (A (e i)) (A (e j)) (A (e k))
        simp_rw [← hL]
        exact map_add L _ _
      map_smul' := by
        intro a V
        ext ⟨i,j,k⟩
        let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
        obtain ⟨L,hL⟩ := rankThreePair_linear_const (A (e i)) (A (e j)) (A (e k))
        change rankThreePair (a • V) (A (e i)) (A (e j)) (A (e k)) =
          a • rankThreePair V (A (e i)) (A (e j)) (A (e k))
        simp_rw [← hL]
        exact map_smul L _ _ }
  L.toContinuousLinearMap

theorem rankThreePair_pullback (A : End n) (T : RankThree n) (u v w : Amb n) :
    rankThreePair (rankThreePullback A T) u v w = rankThreePair T (A u) (A v) (A w) :=
  rankThreePair_ofForm (precomposeRankThreeForm (rankThreeForm T) A) u v w

def rotateRankThree (g : TensorRotationGroup n) (V : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  rankThreePullback (g : End n) (V ((g : End n) x))

theorem rankThreePair_rotate (g : TensorRotationGroup n) (V : Amb n → RankThree n)
    (x a b c : Amb n) :
    rankThreePair (rotateRankThree g V x) a b c =
      rankThreePair (V ((g : End n) x)) ((g : End n) a) ((g : End n) b) ((g : End n) c) :=
  rankThreePair_pullback _ _ _ _ _

theorem rotateRankThree_comp (g h : TensorRotationGroup n) (V : Amb n → RankThree n) (x : Amb n) :
    rotateRankThree g (rotateRankThree h V) x = rotateRankThree (h*g) V x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_rotate,rankThreePair_rotate,rankThreePair_rotate]
  rfl

theorem rotateRankThree_one (V : Amb n → RankThree n) (x : Amb n) :
    rotateRankThree 1 V x = V x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_rotate]
  rfl

theorem rankThreePullback_contDiff_param {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun p : Amb n × End n => rankThreePullback p.2 (V (p.2 p.1))) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hW : ContDiff ℝ ∞ (fun p : Amb n × End n => V (p.2 p.1)) :=
    hV.comp (contDiff_snd.clm_apply contDiff_fst)
  have hE (i : Fin (n+2)) : ContDiff ℝ ∞ (fun p : Amb n × End n => p.2 (e i)) :=
    contDiff_snd.clm_apply contDiff_const
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  change ContDiff ℝ ∞ (fun p : Amb n × End n =>
    rankThreePair (V (p.2 p.1)) (p.2 (e i)) (p.2 (e j)) (p.2 (e k)))
  exact rankThreePair_contDiff hW (hE i) (hE j) (hE k)

noncomputable def rankThreeRotationHeat (hn : 0 < n) (t : NNReal)
    (V : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  ∫ g : TensorRotationGroup n, rotateRankThree g V x ∂tensorHeatLaw n hn t

theorem rankThreeRotationHeat_contDiff (hn : 0 < n) (t : NNReal) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (rankThreeRotationHeat hn t V) :=
  (rotationHeat_compact_param hn t).smooth_integral
    (f := fun x A => rankThreePullback A (V (A x))) (rankThreePullback_contDiff_param hV)

theorem rotateRankThree_joint_continuous {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : Amb n × TensorRotationGroup n => rotateRankThree p.2 V p.1) := by
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  let W : Amb n × End n → RankThree n := fun p => rankThreePullback p.2 (V (p.2 p.1))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hW : Continuous W := (rankThreePullback_contDiff_param hV).continuous
  change Continuous (W ∘ I)
  exact Continuous.comp (g := W) (f := I) hW hI

theorem rotateRankThree_continuous {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    (x : Amb n) : Continuous (fun g : TensorRotationGroup n => rotateRankThree g V x) := by
  let I : TensorRotationGroup n → Amb n × TensorRotationGroup n := fun g => (x,g)
  let W : Amb n × TensorRotationGroup n → RankThree n := fun p => rotateRankThree p.2 V p.1
  have hI : Continuous I := continuous_const.prodMk continuous_id
  have hW : Continuous W := rotateRankThree_joint_continuous hV
  change Continuous (W ∘ I)
  exact Continuous.comp (g := W) (f := I) hW hI

theorem rankThreeRotationHeat_joint_continuous (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => rankThreeRotationHeat hn (Real.toNNReal p.1) V p.2) :=
  tensorHeatLaw_integral_joint_continuous hn (rotateRankThree_joint_continuous hV)

@[simp] theorem rankThreeRotationHeat_zero (hn : 0 < n) (V : Amb n → RankThree n) :
    rankThreeRotationHeat hn 0 V = V := by
  funext x
  unfold rankThreeRotationHeat
  rw [tensorHeatLaw_zero hn,integral_dirac,rotateRankThree_one]

theorem rankThreeRotationHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeRotationHeat hn (s+t) V x = rankThreeRotationHeat hn t (rankThreeRotationHeat hn s V) x := by
  let μ := tensorHeatLaw n hn s
  let ν := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn s
  let : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  have he : tensorHeatLaw n hn (s+t) = μ ∗ₘ ν := rotationHeatProbability_convolution
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) s t
  have hC (y : Amb n) : Continuous (fun g : TensorRotationGroup n => rotateRankThree g V y) :=
    rotateRankThree_continuous hV y
  have hi : Integrable (fun g : TensorRotationGroup n => rotateRankThree g V x) (μ ∗ₘ ν) := by
    rw [← he]
    exact (hC x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold rankThreeRotationHeat
  rw [he,integral_mconv hi]
  let F := fun p : TensorRotationGroup n × TensorRotationGroup n => rotateRankThree (p.1*p.2) V x
  have hF : Continuous F := (hC x).comp continuous_mul
  have hFn : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ h, ∫ g, F (h,g) ∂ν ∂μ) = _
  rw [integral_integral_swap hFn]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∫ h, rotateRankThree (h*g) V x ∂μ) =
    rankThreePullback (g : End n) (∫ h, rotateRankThree h V ((g : End n) x) ∂μ)
  have hi' : Integrable (fun h : TensorRotationGroup n => rotateRankThree h V ((g : End n) x)) μ :=
    (hC _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (rankThreePullback (g : End n)).integral_comp_comm hi']
  apply integral_congr_ae
  exact ae_of_all _ fun h => (rotateRankThree_comp g h V x).symm

end YauGap.Geometry
