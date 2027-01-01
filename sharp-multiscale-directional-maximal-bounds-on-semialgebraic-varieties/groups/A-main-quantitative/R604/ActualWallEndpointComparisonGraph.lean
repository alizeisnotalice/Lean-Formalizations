module
public import R604.ActualWallFiberClosureExact
public import R604.ActualGroupChartGraph


@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def wallEndpointColumnSubst (m n:ℕ)(side:Bool):Fin ((m+1)+n)→MvPolynomial (Fin ((m+2)+n)) ℝ:=
  Fin.addCases (Fin.addCases (fun i=>MvPolynomial.X (Fin.castAdd n (Fin.castAdd 2 i)))
    (fun _=>MvPolynomial.X (Fin.castAdd n (Fin.natAdd m (if side then (1:Fin 2) else 0)))))
      (fun i=>MvPolynomial.X (Fin.natAdd (m+2) i))

theorem wallEndpointColumnSubst_degree (m n:ℕ)(side:Bool)(i:Fin ((m+1)+n)):
    (wallEndpointColumnSubst m n side i).totalDegree≤1:=by
  induction i using Fin.addCases with
  | left i=>induction i using Fin.addCases <;> simp [wallEndpointColumnSubst]
  | right i=>simp [wallEndpointColumnSubst]

theorem wallEndpointColumnSubst_eval {m n:ℕ}(side:Bool)(y:Ambient m)(a c:ℝ)(v:Ambient n):
    saPolynomialMap (wallEndpointColumnSubst m n side) (concatAmbient (cadTuplePoint y ![a,c]) v)=
      concatAmbient (concatAmbient y (scalarPoint (if side then c else a))) v:=by
  ext i
  induction i using Fin.addCases with
  | left i=>
    induction i using Fin.addCases with
    | left i=>simp [saPolynomialMap,saEval,wallEndpointColumnSubst,concatAmbient,cadTuplePoint_base]
    | right i=>fin_cases i;cases side <;>
      simp [saPolynomialMap,saEval,wallEndpointColumnSubst,concatAmbient,cadTuplePoint_suffix,scalarPoint]
  | right i=>simp [saPolynomialMap,saEval,wallEndpointColumnSubst,concatAmbient]

/-- All actual endpoint columns, with their side choices retained.
Their graph is semialgebraic with genuine fixed-variable polynomial
complexity, including endpoints on the prepared boundary. -/
theorem actual_wall_endpoint_comparison_graph {m n d D E:ℕ}
    (A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D)
    (L R:Ambient m→ℝ)(F:Fin d→Ambient m→ℝ→Ambient n)
    (B:Fin d→SAExpr ((m+1)+n))(hBS:∀i,(B i).size≤E)(hBD:∀i,(B i).degree≤E)
    (side:Fin d→Bool)
    (hPrepared:∀y:Ambient m,∀a c:ℝ,maximalWallInterval {t|A.holds (concatAmbient y (scalarPoint t))} a c→
      L y<R y∧L y≤a∧c≤R y∧∀i,Continuous (F i y)∧
        ∀t w,(B i).holds (concatAmbient (concatAmbient y (scalarPoint t)) w)↔
          t∈Ioo (L y) (R y)∧w=F i y t):
    ∃W:Ambient (m+2)→Fin d→Ambient n,
      GroupCarrier ((wallEndpointBudgetPoly m).eval D+
        (1+d*((wallFiberClosureBudgetPoly m n).eval E+1))+
        (wallEndpointBudgetPoly m).eval D+2) m
        (wallEndpointFormula A hS hD).denotation W∧
      ∀y:Ambient m,∀a c:ℝ,∀i,W (cadTuplePoint y ![a,c]) i=F i y (if side i then c else a):=by
  let S:=(wallEndpointFormula A hS hD).denotation
  let W:=fun z i=>F i (wallPrefix (m:=m) (n:=2) z) (z (Fin.natAdd m (if side i then (1:Fin 2) else 0)))
  have hW:∀y:Ambient m,∀a c:ℝ,∀i,W (cadTuplePoint y ![a,c]) i=F i y (if side i then c else a):=by
    intro y a c i
    unfold W
    rw [wallPrefix_tuple,cadTuplePoint_suffix]
    cases h:side i <;> simp
  choose C hCS hCD hC using fun i=>actual_wall_fiber_closure_qe (B i) (hBS i) (hBD i)
  let G:Fin d→SAExpr ((m+2)+n):=fun i=>(C i).subst (wallEndpointColumnSubst m n (side i))
  let H:=cadMarkerGroupGraphFormula G
  let P:SAExpr ((m+2)+d*n):=.conj H (groupChartRestriction (wallEndpointFormula A hS hD))
  have hH:=SAExpr.fixedAll_bound
    (D:=(wallFiberClosureBudgetPoly m n).eval E) (fun i=>(G i).subst (cadGroupColumnSubst (m+2) n d i))
    (by intro i
        have h1:=SAExpr.subst_degree _ (wallEndpointColumnSubst_degree m n (side i)) (C i)
        have h2:=SAExpr.subst_degree _ (cadGroupColumnSubst_degree (m+2) n d i) (G i)
        refine ⟨?_,?_⟩
        · simpa [G,SAExpr.subst_size] using hCS i
        · simp only [Nat.mul_one] at h1 h2
          exact h2.trans (h1.trans (hCD i)))
  have hHS:H.size≤1+d*((wallFiberClosureBudgetPoly m n).eval E+1):=by simpa [H,cadMarkerGroupGraphFormula] using hH.1
  have hHD:H.degree≤1+d*((wallFiberClosureBudgetPoly m n).eval E+1):=by
    by_cases hd:d=0
    · subst d;simp [H,cadMarkerGroupGraphFormula,SAExpr.fixedAll,SAExpr.andList,SAExpr.degree]
    · exact hH.2.trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr hd])
  have hR:=groupChartRestriction_bound (d:=d*n) (wallEndpointFormula A hS hD)
    (wallEndpointFormula_bound A hS hD).1 (wallEndpointFormula_bound A hS hD).2
  have hP:SemialgebraicComplexity ((1+d*((wallFiberClosureBudgetPoly m n).eval E+1))+
      (wallEndpointBudgetPoly m).eval D+2) (groupGraphPoint W '' S):=by
    refine ⟨P,by simp [P,SAExpr.size];omega,by simp only [P,SAExpr.degree,max_le_iff];omega,?_⟩
    ext z
    obtain ⟨p,v,rfl⟩:=cadTuplePoint_surj (n:=m+2) (k:=d*n) z
    obtain ⟨y,u,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=2) p
    have hu:u=![u 0,u 1]:=by funext i;fin_cases i <;> rfl
    rw [hu]
    let a:=u 0
    let c:=u 1
    let z:=cadTuplePoint y ![a,c]
    let v':Ambient (d*n):=WithLp.toLp 2 v
    change P.holds (concatAmbient z v')↔_
    have hPE:P.holds (concatAmbient z v')↔
        z∈S∧∀i,markerGroupDecode v' i=W z i:=by
      change H.holds _∧(groupChartRestriction _).holds _↔_
      rw [groupChartRestriction_exact,cadMarkerGroupGraphFormula_exact]
      constructor
      · rintro ⟨hCols,hZ⟩
        have hI:=(wallEndpointFormula_exact A hS hD y a c).mp hZ
        obtain ⟨hLR,ha,hc,hPrep⟩:=hPrepared y a c hI
        refine ⟨hZ,?_⟩
        intro i
        have hi:=hCols i
        change ((C i).subst (wallEndpointColumnSubst m n (side i))).holds (concatAmbient z (markerGroupDecode v' i)) at hi
        rw [SAExpr.subst_holds,wallEndpointColumnSubst_eval] at hi
        have hEnd:(if side i then c else a)∈Icc (L y) (R y):=by
          cases h:side i <;> simp [h]
          · exact ⟨ha,hI.1.le.trans hc⟩
          · exact ⟨ha.trans hI.1.le,hc⟩
        rw [hC] at hi
        have H:=(actual_wall_closed_fiber_value (B i) y hLR hEnd (F i y) (hPrep i).1 (hPrep i).2 _).mp hi
        rw [hW]
        exact H
      · rintro ⟨hZ,hV⟩
        have hI:=(wallEndpointFormula_exact A hS hD y a c).mp hZ
        obtain ⟨hLR,ha,hc,hPrep⟩:=hPrepared y a c hI
        refine ⟨?_,hZ⟩
        intro i
        have hEnd:(if side i then c else a)∈Icc (L y) (R y):=by
          cases h:side i <;> simp [h]
          · exact ⟨ha,hI.1.le.trans hc⟩
          · exact ⟨ha.trans hI.1.le,hc⟩
        change ((C i).subst (wallEndpointColumnSubst m n (side i))).holds (concatAmbient z (markerGroupDecode v' i))
        rw [SAExpr.subst_holds,wallEndpointColumnSubst_eval,hC]
        apply (actual_wall_closed_fiber_value (B i) y hLR hEnd (F i y) (hPrep i).1 (hPrep i).2 _).mpr
        rw [hV,hW]
    rw [hPE]
    constructor
    · rintro ⟨hz,hv⟩
      refine ⟨z,hz,?_⟩
      change concatAmbient z (markerGroupEncode (W z))=concatAmbient z v'
      congr 1
      rw [show W z=markerGroupDecode v' from funext (fun i=>(hv i).symm),markerGroupEncode_decode]
    · rintro ⟨z',hz',hZ⟩
      change concatAmbient z' (markerGroupEncode (W z'))=concatAmbient z v' at hZ
      obtain ⟨he,hv⟩:=concatAmbient_injective_pair hZ
      subst z'
      exact ⟨hz',fun i=>by rw [←hv,markerGroupDecode_encode]⟩
  refine ⟨W,?_,hW⟩
  have H:=actual_wall_endpoint_groupCarrier A hS hD W hP
  exact ⟨⟨wallEndpointFormula A hS hD,(wallEndpointFormula_bound A hS hD).1.trans (by omega),
      (wallEndpointFormula_bound A hS hD).2.trans (by omega),rfl⟩,
    by obtain ⟨a,haS,haD,ha⟩:=hP;exact ⟨a,haS.trans (by omega),haD.trans (by omega),ha⟩,H.2.2⟩

end
end R604
