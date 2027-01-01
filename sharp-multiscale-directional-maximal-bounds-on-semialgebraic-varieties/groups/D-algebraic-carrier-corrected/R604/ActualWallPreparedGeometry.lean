module
public import R604.ActualWallPreparedGraphData

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def WallPreparedGraphData.wallComplement {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ):Set (Ambient a):=
  {z∈P.S|saEval Q z≠0}

def WallPreparedGraphData.offWallLabels {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ):Type:=
  {z:Ambient m×ℝ|z.1∈P.Y∧z.2∈Ioo (P.l z.1) (P.r z.1)∧saEval Q (P.graphPoint z.1 z.2)≠0}

def WallPreparedGraphData.cellOf {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(z:P.offWallLabels Q):actualTopologicalComponents (P.wallComplement Q):=
  ⟨connectedComponentIn (P.wallComplement Q) (P.graphPoint z.val.1 z.val.2),
    P.graphPoint z.val.1 z.val.2,⟨P.graphPoint_mem z.property.1 z.property.2.1,z.property.2.2⟩,rfl⟩

/-- Actual endpoints and component assignment simultaneously, with
exact semialgebraic graph of all operator comparison rows. All
endpoint intervals are in the original graph component. -/
theorem actual_wall_prepared_geometry {m a n s q D L:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ)(hQ:Q.totalDegree≤L):
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    ∃A:SAExpr (m+1),∃hAS:A.size≤K,∃hAD:A.degree≤K,
    ∃W:Ambient (m+2)→Fin (curveFlatCount s q)→Ambient n,
      GroupCarrier ((wallEndpointBudgetPoly m).eval K+
        (1+curveFlatCount s q*((wallFiberClosureBudgetPoly m n).eval D+1))+
        (wallEndpointBudgetPoly m).eval K+2) m
        (wallEndpointFormula A hAS hAD).denotation W∧
      ∃ l r:P.offWallLabels Q→ℝ,∀z:P.offWallLabels Q,
        l z<z.val.2∧z.val.2<r z∧
        P.l z.val.1≤l z∧r z≤P.r z.val.1∧
        (wallEndpointFormula A hAS hAD).holds (cadTuplePoint z.val.1 ![l z,r z])∧
        W (cadTuplePoint z.val.1 ![l z,r z])=curveComparisonVectors (m:=q) (P.C z.val.1) (l z) (r z)∧
        curveBadSet (P.C z.val.1) (l z) (r z)⊆wallFrequencySet (P.cellOf Q z).val P.X:=by
  let B:=P.chart
  obtain ⟨A,hAS,hAD,hA⟩:=actual_wall_chart_pullback P.hS B Q hQ
  change A.denotation={y∈P.U|saEval Q (P.J y)≠0} at hA
  have hAeq:∀y:Ambient m,∀t:ℝ,A.holds (concatAmbient y (scalarPoint t))↔
      y∈P.Y∧t∈Ioo (P.l y) (P.r y)∧saEval Q (P.graphPoint y t)≠0:=by
    intro y t
    change concatAmbient y (scalarPoint t)∈A.denotation↔_
    rw [hA]
    change (concatAmbient y (scalarPoint t)∈P.U∧saEval Q (P.graphPoint y t)≠0)↔_
    rw [P.hU]
    tauto
  have hInterval:∀y a c,maximalWallInterval {t|A.holds (concatAmbient y (scalarPoint t))} a c→
      y∈P.Y∧P.l y≤a∧c≤P.r y:=by
    intro y a c hI
    have hMid:(a+c)/2∈Ioo a c:=⟨by linarith [hI.1],by linarith [hI.1]⟩
    have hy: y∈P.Y:=((hAeq _ _).mp (hI.2.1 hMid)).1
    have hSub:Ioo a c⊆Ioo (P.l y) (P.r y):=fun t ht=>((hAeq _ _).mp (hI.2.1 ht)).2.1
    have hClosed:=closure_mono hSub
    rw [closure_Ioo hI.1.ne,closure_Ioo (P.hLR y).ne] at hClosed
    exact ⟨hy,(hClosed ⟨le_rfl,hI.1.le⟩).1,(hClosed ⟨hI.1.le,le_rfl⟩).2⟩
  obtain ⟨W,hW,hWE⟩:=actual_wall_endpoint_chain_groups A hAS hAD P.Y P.l P.r P.C
    (fun y _=>P.hLR y) P.B P.hBS P.hBD P.hB hInterval
  refine ⟨A,hAS,hAD,W,hW,?_⟩
  have hChoose:∀z:P.offWallLabels Q,∃l r:ℝ,
      maximalWallInterval {x|A.holds (concatAmbient z.val.1 (scalarPoint x))} l r∧
      z.val.2∈Ioo l r∧P.l z.val.1≤l∧r≤P.r z.val.1∧
      P.graphPoint z.val.1 '' Ioo l r⊆(P.cellOf Q z).val:=by
    intro z
    let y:=z.val.1
    let T:={x:ℝ|A.holds (concatAmbient y (scalarPoint x))}
    have hT:T=(fun x:ℝ=>concatAmbient y (scalarPoint x)) ⁻¹'
        {p∈P.U|saEval Q (P.J p)≠0}:=by
      ext x;change concatAmbient y (scalarPoint x)∈A.denotation↔_
      rw [hA];rfl
    have hOpen:IsOpen T:=by
      rw [hT]
      exact (P.chart.wall_domain_open Q).preimage
        (continuous_concatAmbient_scalar (y:=fun _:ℝ=>y) (t:=id) continuous_const continuous_id)
    have hBound:T⊆Ioo (P.l y) (P.r y):=fun x hx=>((hAeq y x).mp hx).2.1
    have hCont:ContinuousOn (P.graphPoint y) T:=(P.graphPoint_continuousOn z.property.1).mono hBound
    have hMaps:∀x∈T,P.graphPoint y x∈P.wallComplement Q:=by
      intro x hx
      obtain ⟨hy,hx,hQ⟩:=(hAeq _ _).mp hx
      exact ⟨P.graphPoint_mem hy hx,hQ⟩
    exact actual_wall_fiber_in_component _ _ T hCont hOpen hBound hMaps ((hAeq _ _).mpr z.property)
  choose l r hI hPoint hl hr hC using hChoose
  refine ⟨l,r,fun z=>⟨(hPoint z).1,(hPoint z).2,hl z,hr z,
    (wallEndpointFormula_exact A hAS hAD _ _ _).mpr (hI z),hWE _ _ _,?_⟩⟩
  apply actual_wall_fiber_bad_subset _ _ _ _ (hC z)
  intro i j hj
  let h:=P.col.symm ⟨i,⟨j,by rw [P.hb] at hj;omega⟩⟩
  refine ⟨h,?_⟩
  intro x hx
  have hx':x∈Ioo (P.l z.val.1) (P.r z.val.1):=⟨(hl z).trans_lt hx.1,hx.2.trans_le (hr z)⟩
  refine (P.hX _ z.property.1 _ hx' h).trans ?_
  have hh:P.col h=⟨i,⟨j,by rw [P.hb] at hj;omega⟩⟩:=P.col.apply_symm_apply _
  exact congrArg (fun v:Σ i:Fin s,Fin (P.b i+1)=>chainExtended (P.C z.val.1 v.1) v.2.val x) hh

end
end R604
