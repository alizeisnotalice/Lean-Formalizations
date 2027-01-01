module
public import R604.ActualIdentityLineGroupCarrier
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical ENNReal
noncomputable section
def actualRepeatedLineFormula (n:ℕ):SAExpr (n+2*n):=
  SAExpr.fixedAll (fun ij:Fin 2 × Fin n=>.eqZero (MvPolynomial.X (Fin.castAdd (2*n) ij.2)-
    MvPolynomial.X (Fin.natAdd n (finProdFinEquiv (ij.1,ij.2)))))

theorem actualRepeatedLineFormula_exact {n:ℕ}(x:Ambient n)(w:Ambient (2*n)):
    (actualRepeatedLineFormula n).holds (concatAmbient x w)↔∀i:Fin 2,markerGroupDecode w i=x:=by
  unfold actualRepeatedLineFormula
  rw [SAExpr.fixedAll_exact]
  constructor
  · intro H
    intro i
    ext j
    have HH:=H (i,j)
    change saEval _ _=0 at HH
    have H0:x j-w (finProdFinEquiv (i,j))=0:=by simpa [saEval,concatAmbient] using HH
    exact (sub_eq_zero.mp H0).symm
  · intro H ij
    change saEval _ _=0
    have HH:=congrArg (fun v:Ambient n=>v ij.2) (H ij.1)
    simpa [saEval,concatAmbient,markerGroupDecode,sub_eq_zero] using HH.symm

/-- Repeated-vector two-factor group model on an arbitrary semialgebraic vector
carrier, including a zero vector. Identity joint graph has fixed
additional formula complexity and no dimension inflation. -/
theorem actual_repeated_line_group_carrier (n:ℕ):
    ∃C:ℕ,∀{D k:ℕ}{Z:Set (Ambient n)},SemialgebraicComplexity D Z → realDimensionLE Z k→
      GroupCarrier (D+C) k Z (fun v (_:Fin 2)=>v):=by
  let F:=actualRepeatedLineFormula n
  let C:=F.size+F.degree+2
  refine ⟨C,?_⟩
  intro D k Z hZ hDim
  obtain ⟨A,hAS,hAD,hA⟩:=hZ
  let Q:SAExpr (n+2*n):=.conj F (groupChartRestriction A)
  have hR:=groupChartRestriction_bound (d:=2*n) A hAS hAD
  have hQS:Q.size≤D+C:=by simp only [Q,SAExpr.size,C];omega
  have hQD:Q.degree≤D+C:=by simp only [Q,SAExpr.degree,C];exact max_le (by omega) (by omega)
  have hGraph:Q.denotation=groupGraphPoint (fun v (_:Fin 2)=>v) '' Z:=by
    ext z
    obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n) (k:=2*n) z
    let w:Ambient (2*n):=WithLp.toLp 2 u
    change Q.holds (concatAmbient x w)↔_
    have hQ:Q.holds (concatAmbient x w)↔x∈Z∧∀i:Fin 2,markerGroupDecode w i=x:=by
      change F.holds _∧(groupChartRestriction A).holds _↔_
      have hAx:A.holds x↔x∈Z:=by rw [←hA];rfl
      rw [actualRepeatedLineFormula_exact,groupChartRestriction_exact,hAx]
      tauto
    rw [hQ]
    constructor
    · rintro ⟨hx,hw⟩
      refine ⟨x,hx,?_⟩
      change concatAmbient x (markerGroupEncode (fun (_:Fin 2)=>x))=concatAmbient x w
      have HE:(fun (_:Fin 2)=>x)=markerGroupDecode w:=by funext i;exact (hw i).symm
      rw [HE,markerGroupEncode_decode]
    · rintro ⟨y,hy,he⟩
      change concatAmbient y (markerGroupEncode (fun (_:Fin 2)=>y))=concatAmbient x w at he
      obtain ⟨hxy,hw⟩:=concatAmbient_injective_pair he
      subst y
      exact ⟨hy,fun i=>hw ▸ markerGroupDecode_encode (fun (_:Fin 2)=>x) i⟩
  exact ⟨⟨A,hAS.trans (by omega),hAD.trans (by omega),hA⟩,⟨Q,hQS,hQD,hGraph⟩,hDim⟩


end
end R604
