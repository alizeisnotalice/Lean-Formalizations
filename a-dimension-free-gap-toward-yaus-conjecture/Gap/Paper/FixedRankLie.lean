module
public import Gap.Paper.FixedRankIsometry
public import Gap.Geometry.TensorLieDivergence
public import Gap.Geometry.RankThreeLieGreen

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1400000

variable {n k:ℕ}

/-- Infinitesimal action of the genuine arbitrary-rank pullback, not
componentwise scalar differentiation. -/
def fixedRankLieDerivative (K:End n)(V:Amb n→FixedRank n k)(x:Amb n):FixedRank n k:=
  fderiv ℝ (fun A:End n=>fixedRankPullback A (V (A x))) 1 K

theorem fixedRankLieDerivative_contDiff (K:End n){V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fixedRankLieDerivative K V):=by
  let W:End n×Amb n→FixedRank n k:=fun p=>fixedRankPullback p.1 (V (p.1 p.2))
  let F:Amb n×End n→FixedRank n k:=fun p=>fixedRankPullback p.2 (V (p.2 p.1))
  let I:End n×Amb n→Amb n×End n:=fun p=>(p.2,p.1)
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_contDiff_param hV
  have hI:ContDiff ℝ ∞ I:=contDiff_snd.prodMk contDiff_fst
  have hW:ContDiff ℝ ∞ W:=show ContDiff ℝ ∞ (F ∘ I) from hF.comp hI
  have H:ContDiff ℝ ∞ (fun x:Amb n=>fderiv ℝ (fun a:End n=>W (a,x)) 1):=
    contDiff_fderiv_prod_left hW 1
  change ContDiff ℝ ∞ (fun x:Amb n=>(fderiv ℝ (fun a:End n=>W (a,x)) 1) K)
  exact H.clm_apply contDiff_const

theorem fixedRankLieDerivative_add_generator (K J:End n)(V:Amb n→FixedRank n k)(x:Amb n):
    fixedRankLieDerivative (K+J) V x=fixedRankLieDerivative K V x+fixedRankLieDerivative J V x:=by
  unfold fixedRankLieDerivative
  rw [map_add]

theorem fixedRankLieDerivative_smul_generator (r:ℝ)(K:End n)(V:Amb n→FixedRank n k)(x:Amb n):
    fixedRankLieDerivative (r•K) V x=r•fixedRankLieDerivative K V x:=by
  unfold fixedRankLieDerivative
  rw [map_smul]

theorem coordinateRotation_fixedRank_derivative_zero (a b x:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    HasDerivAt (fun t=>rotateFixedRank (coordinateRotation a b t) V x)
      (fixedRankLieDerivative (planeKilling a b) V x) 0:=by
  let W:End n→FixedRank n k:=fun A=>fixedRankPullback A (V (A x))
  let F:Amb n×End n→FixedRank n k:=fun p=>fixedRankPullback p.2 (V (p.2 p.1))
  let I:End n→Amb n×End n:=fun A=>(x,A)
  have hW:ContDiff ℝ ∞ W:=show ContDiff ℝ ∞ (F ∘ I) from
    (fixedRankPullback_contDiff_param hV).comp (show ContDiff ℝ ∞ I from contDiff_const.prodMk contDiff_id)
  have hE:(coordinateRotation a b 0:End n)=1:=by rw [coordinateRotation_zero];rfl
  let G:ℝ→End n:=fun t=>(coordinateRotation a b t:End n)
  have hG:HasDerivAt G (planeKilling a b) 0:=coordinateRotation_end_derivative_zero a b
  have hDW:HasFDerivAt W (fderiv ℝ W 1) (G 0):=hE.symm ▸ (hW.differentiable (by simp) 1).hasFDerivAt
  have hd:=hDW.comp_hasDerivAt 0 hG
  change HasDerivAt (W ∘ G) ((fderiv ℝ W 1) (planeKilling a b)) 0
  exact hd

theorem coordinateRotation_fixedRank_derivative (a b x:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(s:ℝ):
    HasDerivAt (fun t=>rotateFixedRank (coordinateRotation a b t) V x)
      (rotateFixedRank (coordinateRotation a b s) (fixedRankLieDerivative (planeKilling a b) V) x) s:=by
  let g:=coordinateRotation a b s
  let L:=fixedRankPullback (k:=k) (g:End n)
  let y:=(g:End n) x
  have hD:=L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_fixedRank_derivative_zero a b y hV)
  have hInner:HasDerivAt (fun t:ℝ=>t-s) (1-0) s:=(hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hd:=hD.scomp_of_eq s hInner (sub_self s).symm
  have he:(fun t=>rotateFixedRank (coordinateRotation a b t) V x)=
      fun t=>L (rotateFixedRank (coordinateRotation a b (t-s)) V y):=by
    funext t
    change rotateFixedRank (coordinateRotation a b t) V x=
      rotateFixedRank g (rotateFixedRank (coordinateRotation a b (t-s)) V) x
    rw [rotateFixedRank_comp,←coordinateRotation_add,sub_add_cancel]
  rw [he]
  change HasDerivAt (fun t=>L (rotateFixedRank (coordinateRotation a b (t-s)) V y))
    (L (fixedRankLieDerivative (planeKilling a b) V y)) s
  simp only [sub_zero,one_smul] at hd
  change HasDerivAt ((⇑L ∘ fun t => rotateFixedRank (coordinateRotation a b t) V y) ∘ fun t => t-s) _ s
  exact hd

theorem fixedRankLieDerivative_tangent (a b:Amb n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(hT:∀g:TensorRotationGroup n,∀x,‖x‖=Real.sqrt n→
      fixedRankPullback (proj x) (rotateFixedRank g V x)=rotateFixedRank g V x):
    ∀x,‖x‖=Real.sqrt n→fixedRankPullback (proj x) (fixedRankLieDerivative (planeKilling a b) V x)=
      fixedRankLieDerivative (planeKilling a b) V x:=by
  intro x hx
  have hD:=coordinateRotation_fixedRank_derivative_zero a b x hV
  have hD':= (fixedRankPullback (k:=k) (proj x)).hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t=>fixedRankPullback (proj x) (rotateFixedRank (coordinateRotation a b t) V x))
    (fixedRankPullback (proj x) (fixedRankLieDerivative (planeKilling a b) V x)) 0 at hD'
  simp_rw [hT _ x hx] at hD'
  exact hD'.unique hD

end YauGap.Geometry
