module
public import R604.ActualWallAllLabels
public import R604.ActualWallLocalNormEnergy
public import R604.ActualFlatGridDegreeSharp

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- Original Theorem 9.1: the graph and wall, genuine complementary
components, exact individual frequency projections, one common
endpoint group family, the full wall and interior-cell terms,
and the operator-norm version of the final square sum. The
degree complexity is an explicit fixed-variable polynomial and
the projection overlap has exact L^m = L^(k−1) power. No
separation, restriction to rational radii, or arbitrary reallocation
of labels to cells is used. -/
theorem actual_theorem_9_1 {m a n s q D L:ℕ}
    (P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ)(hQ:Q.totalDegree≤L)(hL:1≤L):
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    let α:=P.offWallLabels Q
    let β:=actualTopologicalComponents (P.wallComplement Q)
    let v:=P.original∘P.offWallEmbed Q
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
      ∀(E:Finset P.labels)(U:P.labels→Set (Fin s→ℝ))(f:AmbientL2 (n+1)),
      let EStar:=P.offWallFinset Q E
      let g:=fun i:β=>actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
      let w:=W∘p
      let ES:=fun i:β=>wallCellLabels EStar (P.cellOf Q) i
      let AF:=fun i:β=>actualAllowedSmoothMax (ES i) v (U∘P.offWallEmbed Q)
      let BF:=fun (i:β)(h:AmbientL2 (n+1))=>groupMaximal (ES i) w h
      let localSq:=(∑i∈I,(ennL2Size volume (AF i (g i))+
          C*ennL2Size volume (BF i (g i)))^2)^(1/2:ℝ)
      ennL2Size volume (actualAllowedSmoothMax E P.original U f)≤
        ennL2Size volume (actualAllowedSmoothMax (E.filter (P.onWall Q)) P.original U f)+
        C*ennL2Size volume (groupMaximal EStar w f)+localSq∧
      localSq≤max 1 C*(⨆i∈I,wallL2OperatorNorm (AF i)+strongOperatorNorm 2 (groupMaximal (ES i) w))*
        (ENNReal.ofReal (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ))^(1/2:ℝ)*ENNReal.ofReal ‖f‖:=by
  obtain ⟨C,hC,A,hAS,hAD,W,hW,p,hp,I,hI,hΓ,hEnergy,H⟩:=actual_wall_prepared_offwall P Q hQ hL
  refine ⟨C,hC,A,hAS,hAD,W,hW,p,hp,I,hI,hΓ,hEnergy,?_⟩
  intro E U f
  dsimp only
  let EStar:=P.offWallFinset Q E
  let v:=P.original∘P.offWallEmbed Q
  let w:=W∘p
  let g:=fun i:actualTopologicalComponents (P.wallComplement Q)=>
    actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
  let ES:=fun i=>wallCellLabels EStar (P.cellOf Q) i
  let AF:=fun i=>actualAllowedSmoothMax (ES i) v (U∘P.offWallEmbed Q)
  let BF:=fun i (h:AmbientL2 (n+1))=>groupMaximal (ES i) w h
  constructor
  · have hSplit:=actual_wall_full_label_split P Q E U f
    have hOff:=H EStar (U∘P.offWallEmbed Q) f
    dsimp only at hOff
    have hv:P.original∘P.offWallEmbed Q=(fun (z:P.offWallLabels Q) i=>chainExtended (P.C z.val.1 i) 0 z.val.2):=rfl
    rw [hv] at hSplit ⊢
    let wall:=ennL2Size volume (actualAllowedSmoothMax (E.filter (P.onWall Q)) P.original U f)
    exact hSplit.trans (by simpa only [←add_assoc,wall,EStar] using (add_le_add (le_refl wall) hOff))
  · have HE:=actual_wall_local_operator_norm I AF BF g f C
      (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ) (by positivity)
      (fun i=>actualAllowedSmoothMax_zero _ _ _) (fun i=>groupMaximalL2_zero _ _) (hEnergy f)
    simpa only [AF,BF,wallL2OperatorNorm_group_eq] using HE

/-- The sharpness clause of Theorem 9.1 uses all exact components of
a single flat carrier and its actual positive-measure Fourier test. -/
theorem actual_theorem_9_1_sharpness (m L:ℕ)(hL:0<L):
    ∃ (k:ℕ) (hk:0<k),
    (flatGridPolynomial (m+1) k).totalDegree≤L ∧
    Function.Injective (flatGridCell (k:=m+1) (m:=k)) ∧
    Set.range (flatGridCell (k:=m+1) (m:=k))=
      {C:Set (Ambient (m+1))|∃x∈flatGridComplement (m+1) k,C=connectedComponentIn (flatGridComplement (m+1) k) x} ∧
    ∃ f:AmbientL2 (m+2),0<‖f‖ ∧
      ((L:ℝ)/((m:ℝ)+1))^m*‖f‖^2≤∑j:Fin (m+1)→Fin k,
        ‖actualFrequencyProjection (m+2) (flatGridFrequency j) (flatGridFrequency_measurable hk j) f‖^2:=
  actual_partition_sharp_degree m L hL

/-- Polynomial walls in free parameter coordinates are the special
case of an actual polynomial in original coordinates of the same
degree; on the entire original prepared graph the value agrees. -/
theorem actual_theorem_9_1_parameter_wall {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin (m+1)) ℝ):
    ∃Q':MvPolynomial (Fin a) ℝ,Q'.totalDegree≤Q.totalDegree∧
      ∀z∈P.U,saEval Q' (P.J z)=saEval Q z:=by
  refine ⟨cadCoordinateLiftPolynomial P.e Q,cadCoordinateLiftPolynomial_degree P.e Q,?_⟩
  intro z hz
  rw [cadCoordinateLiftPolynomial_eval,P.hJInverse z hz]

end
end R604
