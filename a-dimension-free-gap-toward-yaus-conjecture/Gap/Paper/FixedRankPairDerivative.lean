module
public import Gap.Paper.FixedRankPair
public import Gap.Paper.FixedRankLie

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Classical
set_option maxHeartbeats 1600000
variable {n k:ℕ}

theorem fixedRankPair_linear (v:Fin k→Amb n):
    ∃L:FixedRank n k→L[ℝ]ℝ,∀T,L T=fixedRankPair T v:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let C:FixedRank n k:=WithLp.toLp 2 (fun a=>∏j,⟪e (a j),v j⟫_ℝ)
  refine ⟨innerSL ℝ C,?_⟩
  intro T
  change ⟪C,T⟫_ℝ=_
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,C,fixedRankPair,e,mul_comm]

theorem hasDerivAt_fixedRankPair {W:ℝ→FixedRank n k}{v:Fin k→ℝ→Amb n}{s:ℝ}
    {U:FixedRank n k}{u:Fin k→Amb n}(hW:HasDerivAt W U s)(hv:∀j,HasDerivAt (v j) (u j) s):
    HasDerivAt (fun t=>fixedRankPair (W t) (fun j=>v j t))
      (fixedRankPair U (fun j=>v j s)+
        ∑j,fixedRankPair (W s) (Function.update (fun j=>v j s) j (u j))) s:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let C (a:Fin k→Fin (n+2))(j:Fin k)(t:ℝ):ℝ:=⟪e (a j),v j t⟫_ℝ
  let D (a:Fin k→Fin (n+2))(j:Fin k):ℝ:=⟪e (a j),u j⟫_ℝ
  let P (a:Fin k→Fin (n+2)):FixedRank n k→L[ℝ]ℝ:=
    PiLp.proj 2 (fun _:Fin k→Fin (n+2)=>ℝ) a
  have hC(a:Fin k→Fin (n+2))(j:Fin k):HasDerivAt (C a j) (D a j) s:=
    (innerSL ℝ (e (a j))).hasFDerivAt.comp_hasDerivAt s (hv j)
  have hPr(a:Fin k→Fin (n+2)):HasDerivAt (fun t=>∏j,C a j t)
      (∑j,(∏l∈Finset.univ.erase j,C a l s)*D a j) s:=by
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun j _=>hC a j))
  have hA (a:Fin k→Fin (n+2)):HasDerivAt (fun t=>P a (W t)*(∏j,C a j t))
      ((P a U)*(∏j,C a j s)+(P a (W s))*(∑j,(∏l∈Finset.univ.erase j,C a l s)*D a j)) s:=
    ((P a).hasFDerivAt.comp_hasDerivAt s hW).mul (hPr a)
  have hSum:=HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>hA a)
  refine hSum.congr_deriv ?_
  change (∑a,((U.ofLp a)*(∏j,C a j s)+(W s).ofLp a*(∑j,(∏l∈Finset.univ.erase j,C a l s)*D a j)))=_
  change _=(∑a,U.ofLp a*∏j,C a j s)+∑j,∑a,(W s).ofLp a*
    ∏l,⟪e (a l),(Function.update (fun j=>v j s) j (u j)) l⟫_ℝ
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  have hUpdate:(fun l=>⟪e (a l),(Function.update (fun j=>v j s) j (u j)) l⟫_ℝ)=
      Function.update (fun l=>C a l s) j (D a j):=by
    funext l
    by_cases h:l=j
    · subst l;simp [C,D]
    · simp [Function.update_of_ne h,C,D]
  rw [hUpdate,Finset.prod_update_of_mem (Finset.mem_univ j)]
  have hEq:(∏l∈Finset.univ.erase j,C a l s)=(∏l∈Finset.univ\{j},C a l s):=by rw [Finset.erase_eq]
  rw [hEq,mul_comm (D a j)]

theorem fixedRankLieDerivative_pair (a b x:Amb n){V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)
    (v:Fin k→Amb n):
    let K:=planeKilling a b
    fixedRankPair (fixedRankLieDerivative K V x) v=
      fixedRankPair (fderiv ℝ V x (K x)) v+
        ∑j,fixedRankPair (V x) (Function.update v j (K (v j))):=by
  intro K
  let g (t:ℝ):End n:=(coordinateRotation a b t:End n)
  have h0:g 0=1:=by change (coordinateRotation a b 0:End n)=1;rw [coordinateRotation_zero];rfl
  have hX:=coordinateRotation_curve_derivative_zero a b x
  change HasDerivAt (fun t=>g t x) (K x) 0 at hX
  have hVd:=((hV.differentiable (by simp) (g 0 x)).hasFDerivAt).comp_hasDerivAt 0 hX
  have hv(j:Fin k):HasDerivAt (fun t=>g t (v j)) (K (v j)) 0:=
    coordinateRotation_curve_derivative_zero a b (v j)
  have hD:=hasDerivAt_fixedRankPair hVd hv
  obtain ⟨L,hL⟩:=fixedRankPair_linear v
  have hL':=L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_fixedRank_derivative_zero a b x hV)
  have hEq:(fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))=
      fun t=>fixedRankPair (V (g t x)) (fun j=>g t (v j)):=by
    funext t
    rw [hL]
    exact fixedRankPair_pullback (g t) (V (g t x)) v
  change HasDerivAt (fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))
    (L (fixedRankLieDerivative K V x)) 0 at hL'
  rw [hEq] at hL'
  rw [hL] at hL'
  have h:=hL'.unique hD
  have h0' (z:Amb n):g 0 z=z:=by rw [h0];rfl
  simpa only [h0',Function.comp_apply] using h

end YauGap.Geometry
