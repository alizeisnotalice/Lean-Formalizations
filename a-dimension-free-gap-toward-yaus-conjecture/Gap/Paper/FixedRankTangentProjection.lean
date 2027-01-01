module
public import Gap.Paper.FixedRankLocalizedJetBound
public import Gap.Paper.FixedRankEnergyComparison
public import Gap.Paper.FixedRankSmoothFamily
public import Gap.Selection.RankThreeTangentProjection

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry
set_option maxHeartbeats 1800000
variable {n rank:ℕ}

def fixedRankTangentProject (V:Amb n→FixedRank n rank)(x:Amb n):FixedRank n rank:=
  fixedRankPullback (proj x) (V x)

theorem fixedRankTangentProject_smooth {V:Amb n→FixedRank n rank}(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fixedRankTangentProject V):=fixedRankPullback_smooth contDiff_proj hV

theorem fixedRankTangentProject_tangent (hn:0<n)(V:Amb n→FixedRank n rank):
    TangentFixedRank (fixedRankTangentProject V):=by
  intro x hx
  exact fixedRankProject_idempotent hn hx (V x)

theorem fixedRankTangentProject_norm_le (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)(T:FixedRank n rank):
    ‖fixedRankPullback (proj x) T‖≤‖T‖:=by
  let P:=fixedRankPullback (k:=rank) (proj x)
  have hStar:star (proj x)=proj x:=by
    rw [ContinuousLinearMap.star_eq_adjoint,proj_adjoint_self]
  have ha:LinearMap.adjoint P.toLinearMap=P.toLinearMap:=by
    unfold P
    rw [fixedRankPullback_adjoint,hStar]
  have he:=LinearMap.adjoint_inner_right P.toLinearMap T (P T)
  rw [ha] at he
  change ⟪T,P (P T)⟫_ℝ=⟪P T,P T⟫_ℝ at he
  rw [show P (P T)=P T from fixedRankProject_idempotent hn hx T,real_inner_self_eq_norm_sq] at he
  have h:=real_inner_le_norm T (P T)
  rw [he] at h
  nlinarith only [h,norm_nonneg T,norm_nonneg (P T),mul_nonneg (norm_nonneg (P T)) (norm_nonneg T)]

theorem fixedRankTangentProject_rotate (g:TensorRotationGroup n)(V:Amb n→FixedRank n rank)(x:Amb n):
    rotateFixedRank g (fixedRankTangentProject V) x=fixedRankPullback (proj x) (rotateFixedRank g V x):=by
  unfold rotateFixedRank fixedRankTangentProject
  rw [fixedRankPullback_comp,fixedRankPullback_comp]
  have he:proj ((g:End n) x)*(g:End n)=(g:End n)*proj x:=by ext1 u;exact proj_rotate g x u
  rw [he]

theorem fixedRankTangentProject_lie {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V)
    (a b x : Amb n) :
    fixedRankLieDerivative (planeKilling a b) (fixedRankTangentProject V) x =
      fixedRankPullback (proj x) (fixedRankLieDerivative (planeKilling a b) V x) := by
  have h₁ := coordinateRotation_fixedRank_derivative_zero a b x (fixedRankTangentProject_smooth hV)
  have h₂ := (fixedRankPullback (proj x)).hasFDerivAt.comp_hasDerivAt 0
    (coordinateRotation_fixedRank_derivative_zero a b x hV)
  have hEq : (fun t => rotateFixedRank (coordinateRotation a b t) (fixedRankTangentProject V) x) =
      (fun t => fixedRankPullback (proj x) (rotateFixedRank (coordinateRotation a b t) V x)) :=
    funext (fun t => fixedRankTangentProject_rotate (coordinateRotation a b t) V x)
  rw [hEq] at h₁
  change HasDerivAt (fun t=>fixedRankPullback (proj x) (rotateFixedRank (coordinateRotation a b t) V x)) _ 0 at h₂
  exact h₁.unique h₂

theorem fixedRankTangentProject_jet_contract (hn : 0 < n) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖fixedRankJet (fixedRankTangentProject V) x‖^2 ≤ ‖fixedRankJet V x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro p hp
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  change ‖a • fixedRankLieDerivative K (fixedRankTangentProject V) x‖^2 ≤
    ‖a • fixedRankLieDerivative K V x‖^2
  have h := fixedRankTangentProject_lie hV (e p.1) (e p.2) x
  change fixedRankLieDerivative K (fixedRankTangentProject V) x =
    fixedRankPullback (proj x) (fixedRankLieDerivative K V x) at h
  rw [h,norm_smul,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (fixedRankTangentProject_norm_le hn hx _) (norm_nonneg a)) 2

theorem fixedRankTangentProject_scaledJet_contract (hn : 0 < n) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (χ : Amb n → ℝ) :
    ‖fixedRankScaledCutJet t χ (fixedRankTangentProject V) x‖^2 ≤ ‖fixedRankScaledCutJet t χ V x‖^2 := by
  rw [fixedRankScaledCutJet_normSq ht,fixedRankScaledCutJet_normSq ht]
  exact mul_le_mul_of_nonneg_left (add_le_add (fixedRankTangentProject_jet_contract hn hV hx)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (fixedRankTangentProject_norm_le hn hx (V x)) 2) (inv_nonneg.mpr ht))) (sq_nonneg _)

end YauGap.Selection
