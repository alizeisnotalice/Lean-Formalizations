module
public import R604.ActualCADSimpleRootEquation
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_saEval_of_coord {n:ℕ}(f:E→Ambient n)(x:E)
    (h:∀j,AnalyticAt ℝ (fun y=>f y j) x)(p:MvPolynomial (Fin n) ℝ):
    AnalyticAt ℝ (fun y=>saEval p (f y)) x:=by
  unfold saEval
  exact AnalyticAt.aeval_mvPolynomial h p

theorem cadSpecialized_eval_analytic_chart {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(f:E→Ambient n)(x:E)(t:ℝ)
    (h:∀j,AnalyticAt ℝ (fun y=>f y j) x):
    AnalyticAt ℝ (fun z:E×ℝ=>(cadSpecializedRealPolynomial F i (f z.1)).eval z.2) (x,t):=by
  have H:∀z:E×ℝ,(cadSpecializedRealPolynomial F i (f z.1)).eval z.2=
      ∑j∈Finset.range (D+1),saEval ((cadProjectedDerivative F i).coeff j) (f z.1)*z.2^j:=by
    intro z
    unfold cadSpecializedRealPolynomial
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (cadProjectedDerivative_specialized_natDegree F hF i (f z.1)) (Nat.lt_succ_self D))]
    apply Finset.sum_congr rfl
    intro j _
    rw [parameterPolynomialSpecialize,Polynomial.coeff_map]
    rfl
  simp_rw [H]
  apply Finset.analyticAt_fun_sum
  intro j _
  have hg:=analytic_saEval_of_coord f x h ((cadProjectedDerivative F i).coeff j)
  have hfst:= (ContinuousLinearMap.fst ℝ E ℝ).analyticAt (x,t)
  have hsnd:= (ContinuousLinearMap.snd ℝ E ℝ).analyticAt (x,t)
  exact (hg.comp hfst).mul (hsnd.pow j)

theorem cadSpecialized_eval_derivative_vertical [CompleteSpace E] {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (i:CADDerivativeIndex s D)(f:E→Ambient n)(x:E)(t:ℝ)
    (h:∀j,AnalyticAt ℝ (fun y=>f y j) x):
    fderiv ℝ (fun z:E×ℝ=>(cadSpecializedRealPolynomial F i (f z.1)).eval z.2) (x,t) (0,1)=
      (cadSpecializedRealPolynomial F i (f x)).derivative.eval t:=by
  have hA:=cadSpecialized_eval_analytic_chart F hF i f x t h
  have hp:HasDerivAt (fun r:ℝ=>(x,r)) ((0,1):E×ℝ) t:=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have H:=hA.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp
  exact H.unique ((cadSpecializedRealPolynomial F i (f x)).hasDerivAt t)

/-- Ordered real sections are analytic in the free chart coordinates
on every open chart of the base cell, derived from the same true
non-nullifying simple-root equation and the actual inverse theorem. -/
theorem actual_cad_ranked_root_analytic_chart [CompleteSpace E] {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hConn:IsPreconnected C)(k:ℕ)
    (hk:∀x:C,k<(cadRealRootUnion (D:=D) F x.val).card)
    (U:Set E)(hU:IsOpen U)(f:E→Ambient n)(hf:MapsTo f U C)
    (hCont:ContinuousOn f U)(x:E)(hx:x∈U)
    (h:∀j,AnalyticAt ℝ (fun y=>f y j) x):
    AnalyticAt ℝ (fun y=>cadRankedSection (D:=D) F k (f y)) x:=by
  obtain ⟨i,hi,hEq⟩:=actual_cad_simple_root_equation F hF C hC hConn ⟨f x,hf hx⟩ k hk
  let t:=cadRankedSection (D:=D) F k (f x)
  let p:E×ℝ→ℝ:=fun z=>(cadSpecializedRealPolynomial F i (f z.1)).eval z.2
  have h0:p (x,t)=0:=(hEq ⟨f x,hf hx⟩).1
  have hA:AnalyticAt ℝ p (x,t):=cadSpecialized_eval_analytic_chart F hF i f x t h
  have hSimple:fderiv ℝ p (x,t) (0,1)≠0:=by
    unfold p
    rw [cadSpecialized_eval_derivative_vertical F hF i f x t h]
    exact (hEq ⟨f x,hf hx⟩).2
  obtain ⟨g,hgt,hga,_,hUnique⟩:=actual_general_analytic_simple_root p x t h0 hA hSimple
  let r:E→ℝ:=fun y=>cadRankedSection (D:=D) F k (f y)
  have hrCont:ContinuousOn r U:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let fU:U→C:=fun y=>⟨f y.val,hf y.property⟩
    have hfU:Continuous fU:=hCont.mapsToRestrict hf
    have hg:Continuous (fun y:C=>cadRankedSection (D:=D) F k y.val):=
      cadRankedSection_continuous (D:=D) F hF C hC k
    have H:=hg.comp hfU
    change Continuous (fun y:U=>cadRankedSection (D:=D) F k (f y.val))
    exact H
  have hrAt:ContinuousAt r x:= (hrCont x hx).continuousAt (hU.mem_nhds hx)
  have hPair:ContinuousAt (fun y:E=>(y,r y)) x:=continuousAt_id.prodMk hrAt
  have hE:∀ᶠy in 𝓝 x,(p (y,r y)=0 → r y=g y):=hPair.tendsto.eventually hUnique
  apply hga.congr
  filter_upwards [hE,hU.mem_nhds hx] with y hy hyU
  exact (hy (hEq ⟨f y,hf hyU⟩).1).symm

end
end R604
