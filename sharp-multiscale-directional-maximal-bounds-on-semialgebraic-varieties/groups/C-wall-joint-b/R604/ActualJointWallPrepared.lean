module
public import R604.ActualWallPreparedGeometry
public import R604.ActualJointWallCanonical
public import R604.ActualJointWallCurveInput

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Source-level Section 9 on the whole actual off-wall label set:
the endpoint comparison group is independent of input and radii,
the components and projections are the original graph components
and their exact frequency zero sets. The bound holds for every
allowable subset of the true radius vectors. -/
theorem actual_joint_wall_prepared_offwall {m a n s q D L:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ)(hQ:Q.totalDegree≤L)(hL:1≤L):
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    let α:=P.offWallLabels Q
    let β:=actualTopologicalComponents (P.wallComplement Q)
    let v:α→Fin s→Ambient (n+1):=fun z i=>chainExtended (P.C z.val.1 i) 0 z.val.2
    ∃C:ℝ≥0∞,C≠⊤∧
    ∃A:SAExpr (m+1),∃hAS:A.size≤K,∃hAD:A.degree≤K,
    ∃W:Ambient (m+2)→Fin (curveFlatCount s q)→Ambient (n+1),
      GroupCarrier ((wallEndpointBudgetPoly m).eval K+
        (1+curveFlatCount s q*((wallFiberClosureBudgetPoly m (n+1)).eval D+1))+
        (wallEndpointBudgetPoly m).eval K+2) m
        (wallEndpointFormula A hAS hAD).denotation W∧
    ∃p:α→Ambient (m+2),(∀z,(wallEndpointFormula A hAS hAD).holds (p z))∧
    ∃I:Finset β,(∀i:β,i∈I)∧
    ∃hΓ:∀i:β,MeasurableSet (wallFrequencySet i.val P.X),
      (∀f:AmbientL2 (n+1),∑i∈I,‖actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f‖^2≤
        (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ)*‖f‖^2)∧
      ∀(E:Finset α)(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)),
      let g:=fun i:β=>actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
      let w:=W∘p
      ennL2Size volume (actualAllowedJointMax Ψ E v U f)≤
        C*ennL2Size volume (groupMaximal E w f)+
        (∑i∈I,(ennL2Size volume (actualAllowedJointMax Ψ (wallCellLabels E (P.cellOf Q) i) v U (g i))+
          C*ennL2Size volume (groupMaximal (wallCellLabels E (P.cellOf Q) i) w (g i)))^2)^(1/2:ℝ):=by
  obtain ⟨C,hC,HC⟩:=actual_joint_wall_curve_input_partition n s q Ψ hΨ
  obtain ⟨A,hAS,hAD,W,hW,l,r,hGeom⟩:=actual_wall_prepared_geometry P Q hQ
  let α:=P.offWallLabels Q
  let β:=actualTopologicalComponents (P.wallComplement Q)
  let v:α→Fin s→Ambient (n+1):=fun z i=>chainExtended (P.C z.val.1 i) 0 z.val.2
  let p:α→Ambient (m+2):=fun z=>cadTuplePoint z.val.1 ![l z,r z]
  have F:=actual_general_mixed_branch_count P.hS P.chart.dimensionExact.2 Q hQ hL
  letI:Finite β:=F.1
  letI:Fintype β:=Fintype.ofFinite β
  let I:Finset β:=Finset.univ
  obtain ⟨hΓ,hEnergy⟩:=actual_wall_graph_projection_overlap hL P.S P.hS P.chart
    (by change 0<m+1;omega) P.X P.hXNonzero P.G P.hGS P.hGD P.hG Q hQ I
  refine ⟨C,hC,A,hAS,hAD,W,hW,p,fun z=>(hGeom z).2.2.2.2.1,I,fun i=>Finset.mem_univ i,hΓ,hEnergy,?_⟩
  intro E U f
  dsimp only
  let g:=fun i:β=>actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
  let w:=W∘p
  have hWE:∀z:α,w z=curveComparisonVectors (m:=q) (P.C z.val.1) (l z) (r z):=
    fun z=>(hGeom z).2.2.2.2.2.1
  obtain ⟨AA,PP,hAA,hPP,hCont,H⟩:=HC E I (P.cellOf Q) (fun z _=>Finset.mem_univ _)
    U (fun z=>P.l z.val.1) (fun z=>P.r z.val.1) l r (fun z=>z.val.2) (fun z=>P.C z.val.1)
    (fun z=>P.hLR z.val.1) (fun z i=>by rw [P.hb];exact P.hq i)
    (fun z _=>(hGeom z).1.trans (hGeom z).2.1)
    (fun z _=>⟨(hGeom z).1.le,(hGeom z).2.1.le⟩)
    (fun i=>wallFrequencySet i.val P.X) hΓ (fun z _=>(hGeom z).2.2.2.2.2.2) f
  have hh:ennL2Size volume (allowedRadiusMax E U AA)=ennL2Size volume (actualAllowedJointMax Ψ E v U f):=
    ennL2Size_congr_ae (actualAllowedJointMax_unique Ψ E v U f AA (fun z _=>hAA z)
      (hCont.mono fun _ hx z hz=>(hx z hz).1))
  have hLocal:∀i:β,ennL2Size volume (allowedRadiusMax (wallCellLabels E (P.cellOf Q) i) U PP)=
      ennL2Size volume (actualAllowedJointMax Ψ (wallCellLabels E (P.cellOf Q) i) v U (g i)):=by
    intro i
    apply ennL2Size_congr_ae
    apply actualAllowedJointMax_unique Ψ
    · intro z hz r
      have he: P.cellOf Q z=i:=(Finset.mem_filter.mp hz).2
      simpa only [he] using hPP z r
    · exact hCont.mono fun x hx z hz=>(hx z (Finset.mem_filter.mp hz).1).2
  have hWFn:w=fun z=>curveComparisonVectors (m:=q) (P.C z.val.1) (l z) (r z):=funext hWE
  simp only at H
  rw [hh] at H
  simp_rw [hLocal,←hWFn] at H
  exact H

end
end R604
