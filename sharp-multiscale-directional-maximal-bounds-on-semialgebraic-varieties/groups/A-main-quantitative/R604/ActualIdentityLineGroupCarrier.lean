module
public import R604.ActualPlaneDirectionImage
public import R604.ActualGroupTheorem21
public import R604.HelperParamPolynomialBudget

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical ENNReal
noncomputable section

def actualIdentityLineFormula (n:ℕ):SAExpr (n+1*n):=
  SAExpr.fixedAll (fun j:Fin n=>.eqZero (MvPolynomial.X (Fin.castAdd (1*n) j)-
    MvPolynomial.X (Fin.natAdd n (finProdFinEquiv ((0:Fin 1),j)))))

theorem actualIdentityLineFormula_exact {n:ℕ}(x:Ambient n)(w:Ambient (1*n)):
    (actualIdentityLineFormula n).holds (concatAmbient x w)↔markerGroupDecode w (0:Fin 1)=x:=by
  unfold actualIdentityLineFormula
  rw [SAExpr.fixedAll_exact]
  constructor
  · intro H
    ext j
    have HH:=H j
    change saEval _ _=0 at HH
    have H0:x j-w (finProdFinEquiv ((0:Fin 1),j))=0:=by simpa [saEval,concatAmbient] using HH
    exact (sub_eq_zero.mp H0).symm
  · intro H j
    change saEval _ _=0
    have HH:=congrArg (fun v:Ambient n=>v j) H
    simpa [saEval,concatAmbient,markerGroupDecode,sub_eq_zero] using HH.symm

/-- One-vector group model on an arbitrary semialgebraic vector
carrier, including a zero vector. Identity joint graph has fixed
additional formula complexity and no dimension inflation. -/
theorem actual_identity_line_group_carrier (n:ℕ):
    ∃C:ℕ,∀{D k:ℕ}{Z:Set (Ambient n)},SemialgebraicComplexity D Z → realDimensionLE Z k→
      GroupCarrier (D+C) k Z (fun v (_:Fin 1)=>v):=by
  let F:=actualIdentityLineFormula n
  let C:=F.size+F.degree+2
  refine ⟨C,?_⟩
  intro D k Z hZ hDim
  obtain ⟨A,hAS,hAD,hA⟩:=hZ
  let Q:SAExpr (n+1*n):=.conj F (groupChartRestriction A)
  have hR:=groupChartRestriction_bound (d:=1*n) A hAS hAD
  have hQS:Q.size≤D+C:=by simp only [Q,SAExpr.size,C];omega
  have hQD:Q.degree≤D+C:=by simp only [Q,SAExpr.degree,C];exact max_le (by omega) (by omega)
  have hGraph:Q.denotation=groupGraphPoint (fun v (_:Fin 1)=>v) '' Z:=by
    ext z
    obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n) (k:=1*n) z
    let w:Ambient (1*n):=WithLp.toLp 2 u
    change Q.holds (concatAmbient x w)↔_
    have hQ:Q.holds (concatAmbient x w)↔x∈Z∧markerGroupDecode w (0:Fin 1)=x:=by
      change F.holds _∧(groupChartRestriction A).holds _↔_
      have hAx:A.holds x↔x∈Z:=by rw [←hA];rfl
      rw [actualIdentityLineFormula_exact,groupChartRestriction_exact,hAx]
      tauto
    rw [hQ]
    constructor
    · rintro ⟨hx,hw⟩
      refine ⟨x,hx,?_⟩
      change concatAmbient x (markerGroupEncode (fun (_:Fin 1)=>x))=concatAmbient x w
      have HE:(fun (_:Fin 1)=>x)=markerGroupDecode w:=by funext i;fin_cases i;exact hw.symm
      rw [HE,markerGroupEncode_decode]
    · rintro ⟨y,hy,he⟩
      change concatAmbient y (markerGroupEncode (fun (_:Fin 1)=>y))=concatAmbient x w at he
      obtain ⟨hxy,hw⟩:=concatAmbient_injective_pair he
      subst y
      exact ⟨hy,hw ▸ markerGroupDecode_encode (fun (_:Fin 1)=>x) 0⟩
  exact ⟨⟨A,hAS.trans (by omega),hAD.trans (by omega),hA⟩,⟨Q,hQS,hQD,hGraph⟩,hDim⟩

/-- Fixed chart-direction norm bound with exact min(k,c) exponent
and uniform in the original angular/dilation parameter ω. -/
theorem actual_plane_direction_group_upper {n d:ℕ}(e:Fin d↪Fin (n+1))(k:ℕ):
    ∃C M:ℕ,∀{D N:ℕ},1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      ∀ω:Ambient d,∀F:Finset (Ambient (n+1)),(∀v∈F,v∈planeChartDirections Z e ω)→F.card≤N→
      strongOperatorNorm 2 (groupMaximal F (fun v (_:Fin 1)=>v))≤
        (M:ℝ≥0∞)*((cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2)+C:ℕ):ℝ≥0∞)^M*
          ENNReal.ofReal (directionalPhi (min k (n+1-d)) N):=by
  obtain ⟨C1,hC1⟩:=actual_plane_direction_image e
  obtain ⟨C2,hC2⟩:=actual_identity_line_group_carrier (n+1)
  obtain ⟨M,hM,HM⟩:=actual_theorem_2_1 (n+1) n 1 (min k (n+1-d))
  let C:=C1+C2+2
  refine ⟨C,M,?_⟩
  intro D N hN Z hZ ω F hF hCard
  obtain ⟨hS,hDim⟩:=hC1 hZ ω
  have hGC:=hC2 hS hDim
  let B:=cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2)+C
  have hBudget:cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C1+2*(n+1)+2)+C2≤B:=by
    have H:cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C1+2*(n+1)+2)≤
      cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2):=by
      rw [←cadExistBlockBudgetPoly_eval,←cadExistBlockBudgetPoly_eval]
      exact paramNatPoly_eval_mono _ (by dsimp [C];omega)
    dsimp [B,C] at *;omega
  have hGC':GroupCarrier B (min k (n+1-d)) (planeChartDirections Z e ω) (fun v (_:Fin 1)=>v):=by
    obtain ⟨hA,hB,hDim'⟩:=hGC
    obtain ⟨A,hAS,hAD,hA⟩:=hA
    obtain ⟨G,hGS,hGD,hG⟩:=hB
    exact ⟨⟨A,hAS.trans hBudget,hAD.trans hBudget,hA⟩,⟨G,hGS.trans hBudget,hGD.trans hBudget,hG⟩,hDim'⟩
  exact HM (D:=B) (N:=N) (by dsimp [B,C];omega) hN hGC' F hF hCard

end
end R604
