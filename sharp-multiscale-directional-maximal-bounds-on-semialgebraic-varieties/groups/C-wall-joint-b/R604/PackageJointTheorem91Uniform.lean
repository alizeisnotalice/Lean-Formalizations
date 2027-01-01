module
public import R604.PackageJointTheorem91
public import R604.PackageJointUniformReceiver
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
theorem paper_joint_theorem_9_1_uniform (m a n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{D L:ℕ}
    (P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ),Q.totalDegree≤L→1≤L→
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    let α:=P.offWallLabels Q
    let β:=actualTopologicalComponents (P.wallComplement Q)
    let v:=P.original∘P.offWallEmbed Q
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
  obtain ⟨C,hC,H0⟩:=paper_actual_joint_wall_prepared_offwall_uniform m a n s q Ψ hΨ
  refine ⟨C,hC,?_⟩
  intro D L P Q hQ hL
  obtain ⟨A,hAS,hAD,W,hW,p,hp,I,hI,hΓ,hEnergy,H⟩:=H0 P Q hQ hL
  have hB:=wallEndpointFormula_bound A hAS hAD
  refine ⟨wallEndpointFormula A hAS hAD,hB.1,hB.2,W,hW,p,hp,I,hI,hΓ,hEnergy,fun f z=>actualAllowedJointRep Ψ (P.original z) f,?_,?_,?_⟩
  · exact fun f z r=>(actualAllowedJointRep_spec Ψ (P.original z) f).1 r
  · intro f z;exact (actualAllowedJointRep_spec Ψ (P.original z) f).2
  · intro E U f
    dsimp only
    let EStar:=P.offWallFinset Q E
    let v:=P.original∘P.offWallEmbed Q
    let w:=W∘p
    let g:=fun i:actualTopologicalComponents (P.wallComplement Q)=>
      actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
    let ES:=fun i=>wallCellLabels EStar (P.cellOf Q) i
    let AF:=fun i=>actualAllowedJointMax Ψ (ES i) v (U∘P.offWallEmbed Q)
    let BF:=fun i (h:AmbientL2 (n+1))=>groupMaximal (ES i) w h
    change ennL2Size volume (actualAllowedJointMax Ψ E P.original U f)≤
      ennL2Size volume (actualAllowedJointMax Ψ (E.filter (P.onWall Q)) P.original U f)+
        C*ennL2Size volume (groupMaximal EStar w f)+
          (∑i∈I,(ennL2Size volume (AF i (g i))+C*ennL2Size volume (BF i (g i)))^2)^(1/2:ℝ) ∧
      (∑i∈I,(ennL2Size volume (AF i (g i))+C*ennL2Size volume (BF i (g i)))^2)^(1/2:ℝ)≤
        max 1 C*(⨆i∈I,wallL2OperatorNorm (AF i)+strongOperatorNorm 2 (groupMaximal (ES i) w))*
        (ENNReal.ofReal (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ))^(1/2:ℝ)*ENNReal.ofReal ‖f‖
    constructor
    · have hSplit:=actual_joint_wall_full_label_split Ψ P Q E U f
      have hOff:=H EStar (U∘P.offWallEmbed Q) f
      dsimp only at hOff
      have hv:P.original∘P.offWallEmbed Q=(fun (z:P.offWallLabels Q) i=>chainExtended (P.C z.val.1 i) 0 z.val.2):=rfl
      dsimp only [AF,v]
      rw [hv] at hSplit ⊢
      let wall:=ennL2Size volume (actualAllowedJointMax Ψ (E.filter (P.onWall Q)) P.original U f)
      exact hSplit.trans (by simpa only [←add_assoc,wall,EStar] using (add_le_add (le_refl wall) hOff))
    · have HE:=actual_wall_local_operator_norm I AF BF g f C
        (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ) (by positivity)
        (fun i=>actualAllowedJointMax_zero Ψ _ _ _) (fun i=>groupMaximalL2_zero _ _) (hEnergy f)
      simpa only [AF,BF,wallL2OperatorNorm_group_eq] using HE

end
end R604
