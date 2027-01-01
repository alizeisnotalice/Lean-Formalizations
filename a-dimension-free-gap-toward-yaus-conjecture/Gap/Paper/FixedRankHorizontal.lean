module
public import Gap.Paper.FixedRankPairDerivative
public import Gap.Paper.FixedRankSemigroup
public import Gap.Paper.FixedRankLieGreen
public import Gap.Geometry.RankThreeHorizontal

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Classical
set_option maxHeartbeats 1600000
variable {n k:ℕ}

theorem fixedRankPair_update_zero (T:FixedRank n k)(v:Fin k→Amb n)(j:Fin k):
    fixedRankPair T (Function.update v j 0)=0:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑a,T.ofLp a*∏l,⟪e (a l),Function.update v j 0 l⟫_ℝ)=0
  apply Finset.sum_eq_zero
  intro a _
  have h:(∏l,⟪e (a l),Function.update v j 0 l⟫_ℝ)=0:=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [h,mul_zero]

theorem fixedRankPair_proj_slots {T:FixedRank n k}(x:Amb n)(h:fixedRankPullback (proj x) T=T)
    (v:Fin k→Amb n):fixedRankPair T (fun j=>proj x (v j))=fixedRankPair T v:=by
  rw [←fixedRankPair_pullback,h]

theorem fixedRankLieDerivative_tangent_planar (a b:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(hT:TangentFixedRank V):
    TangentFixedRank (fixedRankLieDerivative (planeKilling a b) V):=
  fixedRankLieDerivative_tangent a b hV (fun g=>rotateFixedRank_tangent hT g)

def covDFixedRank (V:Amb n→FixedRank n k)(x u:Amb n):FixedRank n k:=
  fixedRankPullback (proj x) (fderiv ℝ V x (proj x u))

def fixedRankGradientSq (V:Amb n→FixedRank n k)(x:Amb n):ℝ:=
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑i,‖covDFixedRank V x (e i)‖^2

theorem fixedRankGradientSq_eq_basis (V:Amb n→FixedRank n k)(x:Amb n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ (Amb n)):
    fixedRankGradientSq V x=∑i,‖covDFixedRank V x (b i)‖^2:=by
  let D:Amb n→L[ℝ]FixedRank n k:=(fixedRankPullback (proj x)).comp ((fderiv ℝ V x).comp (proj x))
  let F:Amb n→ₗ[ℝ]Amb n→ₗ[ℝ]ℝ:=LinearMap.mk₂ ℝ (fun u v=>⟪D u,D v⟫_ℝ)
    (by intro u v w;rw [map_add,inner_add_left])
    (by intro r u v;rw [map_smul,real_inner_smul_left,smul_eq_mul])
    (by intro u v w;rw [map_add,inner_add_right])
    (by intro r u v;rw [map_smul,real_inner_smul_right,smul_eq_mul])
  have he(u:Amb n):F u u=‖covDFixedRank V x u‖^2:=by
    change ⟪D u,D u⟫_ℝ=‖D u‖^2
    exact real_inner_self_eq_norm_sq _
  simpa only [fixedRankGradientSq,he] using
    sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b F

theorem fixedRankLieDerivative_of_horizontal_planar (hn:0<n)(a b:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(hT:TangentFixedRank V)
    {x:Amb n}(hx:‖x‖=Real.sqrt n)
    (hHor:∀u,proj x (planeKilling a b (proj x u))=0):
    fixedRankLieDerivative (planeKilling a b) V x=covDFixedRank V x (planeKilling a b x):=by
  let K:=planeKilling a b
  let P:=proj x
  have hP:P (K x)=K x:=by
    change proj x (K x)=_
    have hk:⟪x,K x⟫_ℝ=0:=(real_inner_comm _ _).trans (planeKilling_tangent a b x)
    rw [proj_apply,hk,zero_smul,smul_zero,sub_zero]
  have hT₀:=hT x hx
  have hT₁:=fixedRankLieDerivative_tangent_planar a b hV hT x hx
  have hP₂(u:Amb n):P (P u)=P u:=proj_idempotent hn hx u
  apply fixedRank_ext
  intro v
  rw [←fixedRankPair_proj_slots x hT₁ v,fixedRankLieDerivative_pair a b x hV]
  have hVj(j:Fin k):fixedRankPair (V x) (Function.update (fun l=>P (v l)) j (K (P (v j))))=0:=by
    let w:=Function.update (fun l=>P (v l)) j (K (P (v j)))
    change fixedRankPair (V x) w=0
    rw [←fixedRankPair_proj_slots x hT₀ w]
    have hw:(fun l=>P (w l))=Function.update (fun l=>P (v l)) j 0:=by
      funext l
      by_cases h:l=j
      · subst l;simp only [w,Function.update_self];exact hHor (v j)
      · simp only [w,Function.update_of_ne h,hP₂]
    rw [hw]
    exact fixedRankPair_update_zero _ _ _
  change fixedRankPair (fderiv ℝ V x (K x)) (fun j=>P (v j))+
    ∑j,fixedRankPair (V x) (Function.update (fun l=>P (v l)) j (K (P (v j))))=_
  simp only [hVj,Finset.sum_const_zero,add_zero,covDFixedRank,fixedRankPair_pullback]
  change _=fixedRankPair (fderiv ℝ V x (P (K x))) (fun j=>P (v j))
  rw [hP]

end YauGap.Geometry
