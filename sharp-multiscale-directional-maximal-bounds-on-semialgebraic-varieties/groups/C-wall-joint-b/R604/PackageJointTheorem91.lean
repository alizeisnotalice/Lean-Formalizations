module
public import R604.ActualJointWallPartition
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
theorem paper_joint_theorem_9_1 {m a n s q D L:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ)(hQ:Q.totalDegree≤L)(hL:1≤L):
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    let α:=P.offWallLabels Q
    let β:=actualTopologicalComponents (P.wallComplement Q)
    let v:=P.original∘P.offWallEmbed Q
    ∃C:ℝ≥0∞,C≠⊤∧
    ∃B:SAExpr (m+2),B.size≤(wallEndpointBudgetPoly m).eval K∧B.degree≤(wallEndpointBudgetPoly m).eval K∧
    ∃W:Ambient (m+2)→Fin (curveFlatCount s q)→Ambient (n+1),
      GroupCarrier ((wallEndpointBudgetPoly m).eval K+
        (1+curveFlatCount s q*((wallFiberClosureBudgetPoly m (n+1)).eval D+1))+
        (wallEndpointBudgetPoly m).eval K+2) m
        B.denotation W∧
    ∃p:α→Ambient (m+2),(∀z,B.holds (p z))∧
    ∃I:Finset β,(∀i:β,i∈I)∧
    ∃hΓ:∀i:β,MeasurableSet (wallFrequencySet i.val P.X),
      (∀f:AmbientL2 (n+1),∑i∈I,‖actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f‖^2≤
        (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ)*‖f‖^2)∧
      ∃R:AmbientL2 (n+1)→P.labels→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀f z r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ (P.original z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R f z r)∧
      (∀f z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R f z r x))∧
      ∀(E:Finset P.labels)(U:P.labels→Set (Fin s→ℝ))(f:AmbientL2 (n+1)),
      let EStar:=P.offWallFinset Q E
      let g:=fun i:β=>actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
      let w:=W∘p
      let ES:=fun i:β=>wallCellLabels EStar (P.cellOf Q) i
      let AF:=fun (i:β) (h:AmbientL2 (n+1))=>allowedRadiusMax (ES i) (U∘P.offWallEmbed Q) (R h∘P.offWallEmbed Q)
      let BF:=fun (i:β)(h:AmbientL2 (n+1))=>groupMaximal (ES i) w h
      let localSq:=(∑i∈I,(ennL2Size volume (AF i (g i))+
          C*ennL2Size volume (BF i (g i)))^2)^(1/2:ℝ)
      ennL2Size volume (allowedRadiusMax E U (R f))≤
        ennL2Size volume (allowedRadiusMax (E.filter (P.onWall Q)) U (R f))+
        C*ennL2Size volume (groupMaximal EStar w f)+localSq∧
      localSq≤max 1 C*(⨆i∈I,wallL2OperatorNorm (AF i)+strongOperatorNorm 2 (groupMaximal (ES i) w))*
        (ENNReal.ofReal (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ))^(1/2:ℝ)*ENNReal.ofReal ‖f‖:=by
  obtain ⟨C,hC,A,hAS,hAD,W,hW,p,hp,I,hI,hΓ,hEnergy,H⟩:=actual_joint_theorem_9_1 Ψ hΨ P Q hQ hL
  have hB:=wallEndpointFormula_bound A hAS hAD
  refine ⟨C,hC,wallEndpointFormula A hAS hAD,hB.1,hB.2,W,hW,p,hp,I,hI,hΓ,hEnergy,fun f z=>actualAllowedJointRep Ψ (P.original z) f,?_,?_,?_⟩
  · exact fun f z r=>(actualAllowedJointRep_spec Ψ (P.original z) f).1 r
  · intro f z;exact (actualAllowedJointRep_spec Ψ (P.original z) f).2
  · exact H

end
end R604
