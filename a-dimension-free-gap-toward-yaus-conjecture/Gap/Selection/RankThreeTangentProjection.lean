module

public import Gap.Selection.CovariantHeatJetNorm
public import Gap.Geometry.TensorHeatCovariance

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def rankThreeTangentProject (V : Amb n → RankThree n) (x : Amb n) : RankThree n :=
  rankThreePullback (proj x) (V x)

set_option maxHeartbeats 950000 in
theorem rankThreeTangentProject_smooth {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (rankThreeTangentProject V) := by
  let e : OrthonormalBasis (Fin (n+2)) ℝ (Amb n) := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply (contDiff_euclidean (f := rankThreeTangentProject V)).mpr
  rintro ⟨i,j,k⟩
  have hP (a : Amb n) : ContDiff ℝ ∞ (fun x : Amb n => proj x a) := contDiff_proj.clm_apply contDiff_const
  have he (x : Amb n) :
      (rankThreeTangentProject V x).ofLp (i,j,k) =
        rankThreePair (V x) (proj x (e i)) (proj x (e j)) (proj x (e k)) :=
    (rankThreePair_e (rankThreeTangentProject V x) i j k).symm.trans
      (rankThreePair_pullback (proj x) (V x) (e i) (e j) (e k))
  change ContDiff ℝ ∞ (fun x : Amb n => (rankThreeTangentProject V x).ofLp (i,j,k))
  rw [funext he]
  exact rankThreePair_contDiff hV (hP (e i)) (hP (e j)) (hP (e k))

theorem rankThreeTangentProject_proj_radial (hn : 0 < n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : proj x x = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [proj_apply,real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (by positivity),smul_smul,
    inv_mul_cancel₀ hnR,one_smul,sub_self]

theorem rankThreeTangentProject_tangent (hn : 0 < n) (V : Amb n → RankThree n) :
    TangentRankThree (rankThreeTangentProject V) := by
  intro x hx
  have hz := rankThreeTangentProject_proj_radial hn hx
  constructor
  · intro v w
    rw [rankThreeTangentProject,rankThreePair_pullback,hz,← rankThreeForm_apply,map_zero]
    rfl
  · constructor
    · intro u w
      rw [rankThreeTangentProject,rankThreePair_pullback,hz,← rankThreeForm_apply,map_zero]
      rfl
    · intro u v
      rw [rankThreeTangentProject,rankThreePair_pullback,hz,← rankThreeForm_apply,map_zero]

theorem rankThreeTangentProject_norm_le (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (T : RankThree n) : ‖rankThreePullback (proj x) T‖ ≤ ‖T‖ := by
  obtain ⟨b,e,h₀,h₁⟩ := exists_round_adapted_basis hn hx
  have hP₀ : proj x (e 0) = 0 := by
    rw [h₀,map_smul,rankThreeTangentProject_proj_radial hn hx,smul_zero]
  have hP₁ (i : Fin (n+1)) : proj x (e i.succ) = e i.succ := by
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    rw [h₁,proj_apply,hOrth,zero_smul,smul_zero,sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [rankThreeSq_eq_basis (rankThreePullback (proj x) T) e e e,rankThreeSq_eq_basis T e e e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  rw [rankThreePair_pullback]
  cases i using Fin.cases
  · rw [hP₀,← rankThreeForm_apply,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,zero_pow two_ne_zero]
    exact sq_nonneg _
  · cases j using Fin.cases
    · rw [hP₀,← rankThreeForm_apply,map_zero,LinearMap.zero_apply,zero_pow two_ne_zero]
      exact sq_nonneg _
    · cases k using Fin.cases
      · rw [hP₀,← rankThreeForm_apply,map_zero,zero_pow two_ne_zero]
        exact sq_nonneg _
      · simp only [hP₁,le_refl]

theorem rankThreeTangentProject_rotate (g : TensorRotationGroup n) (V : Amb n → RankThree n)
    (x : Amb n) :
    rotateRankThree g (rankThreeTangentProject V) x =
      rankThreePullback (proj x) (rotateRankThree g V x) := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_rotate,rankThreeTangentProject,rankThreePair_pullback,
    rankThreePair_pullback,rankThreePair_rotate,proj_rotate,proj_rotate,proj_rotate]

theorem rankThreeTangentProject_lie {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    (a b x : Amb n) :
    rankThreeLieDerivative (planeKilling a b) (rankThreeTangentProject V) x =
      rankThreePullback (proj x) (rankThreeLieDerivative (planeKilling a b) V x) := by
  have h₁ := coordinateRotation_rankThree_derivative_zero a b x (rankThreeTangentProject_smooth hV)
  have h₂ := (rankThreePullback (proj x)).hasFDerivAt.comp_hasDerivAt 0
    (coordinateRotation_rankThree_derivative_zero a b x hV)
  have hEq : (fun t => rotateRankThree (coordinateRotation a b t) (rankThreeTangentProject V) x) =
      (fun t => rankThreePullback (proj x) (rotateRankThree (coordinateRotation a b t) V x)) :=
    funext (fun t => rankThreeTangentProject_rotate (coordinateRotation a b t) V x)
  rw [hEq] at h₁
  exact h₁.unique h₂

theorem rankThreeTangentProject_jet_contract (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖rankThreeJet (rankThreeTangentProject V) x‖^2 ≤ ‖rankThreeJet V x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro p hp
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  change ‖a • rankThreeLieDerivative K (rankThreeTangentProject V) x‖^2 ≤
    ‖a • rankThreeLieDerivative K V x‖^2
  have h := rankThreeTangentProject_lie hV (e p.1) (e p.2) x
  change rankThreeLieDerivative K (rankThreeTangentProject V) x =
    rankThreePullback (proj x) (rankThreeLieDerivative K V x) at h
  rw [h,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (rankThreeTangentProject_norm_le hn hx _) (norm_nonneg a)) 2

theorem rankThreeTangentProject_scaledJet_contract (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (χ : Amb n → ℝ) :
    ‖rankThreeScaledCutJet t χ (rankThreeTangentProject V) x‖^2 ≤ ‖rankThreeScaledCutJet t χ V x‖^2 := by
  rw [rankThreeScaledCutJet_normSq ht,rankThreeScaledCutJet_normSq ht]
  exact mul_le_mul_of_nonneg_left (add_le_add (rankThreeTangentProject_jet_contract hn hV hx)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (rankThreeTangentProject_norm_le hn hx (V x)) 2) (inv_nonneg.mpr ht))) (sq_nonneg _)

end YauGap.Selection
