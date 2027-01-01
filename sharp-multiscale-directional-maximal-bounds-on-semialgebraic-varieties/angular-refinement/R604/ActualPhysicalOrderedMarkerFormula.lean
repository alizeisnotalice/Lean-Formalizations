module
public import R604.ActualPhysicalMarkerUnionFormula
public import R604.ActualMarkerInfimumFormula

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def cadMarkerOrderedRaw {m D:ℕ}(R:SAExpr (m+1))(hS:R.size≤D)(hD:R.degree≤D)
    (Aright G:SAExpr (m+1)):SAExpr (m+3):=
  .conj (Aright.subst (cadTupleSelect ![1])) (.conj (G.subst (cadTupleSelect ![2]))
    ((cadMarkerInfFormula R hS hD).subst (cadTupleSelect ![1,2,0])))

theorem cadMarkerOrderedRaw_exact {m D:ℕ}(R:SAExpr (m+1))(hS:R.size≤D)(hD:R.degree≤D)
    (Aright G:SAExpr (m+1))(y:Ambient m)(h c z:ℝ):
    (cadMarkerOrderedRaw R hS hD Aright G).holds (cadTuplePoint y ![h,c,z])↔
      Aright.holds (concatAmbient y (scalarPoint c))∧G.holds (concatAmbient y (scalarPoint z))∧
      h=sInf (insert c {u:ℝ|R.holds (concatAmbient y (scalarPoint u))∧z<u}):=by
  simp only [cadMarkerOrderedRaw,SAExpr.holds,cadTupleSelectExpr_exact]
  have h1:(![h,c,z]:Fin 3→ℝ)∘(![1]:Fin 1→Fin 3)=![c]:=by funext i;fin_cases i;rfl
  have h2:(![h,c,z]:Fin 3→ℝ)∘(![2]:Fin 1→Fin 3)=![z]:=by funext i;fin_cases i;rfl
  have h3:(![h,c,z]:Fin 3→ℝ)∘(![1,2,0]:Fin 3→Fin 3)=![c,z,h]:=by funext i;fin_cases i <;> rfl
  rw [h1,h2,h3,cadMarkerInfFormula_exact]
  have h4:∀t:ℝ,cadTuplePoint y ![t]=concatAmbient y (scalarPoint t):=by
    intro t;unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  rw [h4,h4]

def cadMarkerOrderedRawBudget (m D E E':ℕ):ℕ:=
  E+E'+(cadQEBudget (m+3) (cadMarkerInfRawBudget m D+1)+1)+2

theorem cadMarkerOrderedRaw_bound {m D E E':ℕ}(R:SAExpr (m+1))(hS:R.size≤D)(hD:R.degree≤D)
    (Aright G:SAExpr (m+1))(hRS:Aright.size≤E)(hRD:Aright.degree≤E)(hGS:G.size≤E')(hGD:G.degree≤E'):
    (cadMarkerOrderedRaw R hS hD Aright G).size≤cadMarkerOrderedRawBudget m D E E'∧
      (cadMarkerOrderedRaw R hS hD Aright G).degree≤cadMarkerOrderedRawBudget m D E E':=by
  have H:=cadForallFormula_bound (cadMarkerInfRaw R hS hD) (cadMarkerInfRaw_bound R hS hD).1 (cadMarkerInfRaw_bound R hS hD).2
  let B:=cadQEBudget (m+3) (cadMarkerInfRawBudget m D+1)+1
  have h1: (Aright.subst (cadTupleSelect (k:=3) ![1])).degree≤E:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=3) ![1]) _).trans (by simpa using hRD)
  have h2: (G.subst (cadTupleSelect (k:=3) ![2])).degree≤E':=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=3) ![2]) _).trans (by simpa using hGD)
  have h3: ((cadMarkerInfFormula R hS hD).subst (cadTupleSelect (k:=3) ![1,2,0])).degree≤B:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=3) ![1,2,0]) _).trans (by rw [mul_one];exact H.2)
  have h4:(cadMarkerInfFormula R hS hD).size≤B:=H.1
  unfold cadMarkerOrderedRaw cadMarkerOrderedRawBudget
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.trans (by omega)))⟩

def physicalOrderedMarkerBudget (m D E:ℕ):ℕ→ℕ
  | 0 => E
  | j+1 => cadExistBlockBudget (m+1) 2 (cadMarkerOrderedRawBudget m D E (physicalOrderedMarkerBudget m D E j))

/-- The j-th actual ordered height (successive infimum, not arbitrary
root selection) has a true uniformly bounded semialgebraic graph, even
for degenerate infinite zero sets. This is uniform before the columns. -/
theorem actual_physical_ordered_marker_formula {m n s E D:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(η:Ambient n)
    (R:SAExpr (m+1))(hRS:R.size≤D)(hRD:R.degree≤D)
    (hR:∀z:α,∀u:ℝ,R.holds (concatAmbient (P.y z) (scalarPoint u))↔u∈actualFiberMarkers (P.D z) η)
    (j:ℕ):
    ∃G:SAExpr (m+1),G.size≤physicalOrderedMarkerBudget m D E j∧G.degree≤physicalOrderedMarkerBudget m D E j∧
      ∀z:α,∀h:ℝ,G.holds (concatAmbient (P.y z) (scalarPoint h))↔h=orderedMarkerHeight (P.D z) η j:=by
  induction j with
  | zero=>
    refine ⟨P.Aleft,P.hLS,P.hLD,fun z h=>?_⟩
    change P.Aleft.holds (concatAmbient (P.y z) (scalarPoint h))↔h=P.a z
    constructor
    · intro hh
      have H:=P.hLeft (concatAmbient (P.y z) (scalarPoint h)) hh
        (concatAmbient (P.y z) (scalarPoint (P.a z))) (P.hLa z) (fun i=>by simp [concatAmbient_cast])
      have H':=congrArg (fun v=>v (Fin.last m)) H
      simpa [concatAmbient_last] using H'
    · rintro rfl;exact P.hLa z
  | succ j ih=>
    obtain ⟨G,hGS,hGD,hG⟩:=ih
    let T:=cadMarkerOrderedRaw R hRS hRD P.Aright G
    have hT:=cadMarkerOrderedRaw_bound R hRS hRD P.Aright G P.hRS P.hRD hGS hGD
    obtain ⟨H,hHS,hHD,hH⟩:=actual_cad_quantitative_block_existential (n:=m+1) (m:=2) T hT.1 hT.2
    refine ⟨H,hHS,hHD,fun z h=>?_⟩
    have hTuple:∀w:Ambient 2,concatAmbient (concatAmbient (P.y z) (scalarPoint h)) w=cadTuplePoint (P.y z) ![h,w 0,w 1]:=by
      intro w
      have hW:w=concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1)):=by ext i;fin_cases i <;> rfl
      calc
        _=concatAmbient (concatAmbient (P.y z) (scalarPoint h)) (concatAmbient (scalarPoint (w 0)) (scalarPoint (w 1))):=congrArg _ hW
        _=concatAmbient (concatAmbient (concatAmbient (P.y z) (scalarPoint h)) (scalarPoint (w 0))) (scalarPoint (w 1)):=(concatAmbient_assoc_last _ _ _).symm
        _=concatAmbient (P.y z) (concatAmbient (concatAmbient (scalarPoint h) (scalarPoint (w 0))) (scalarPoint (w 1))):=by rw [concatAmbient_assoc_last (P.y z),concatAmbient_assoc_last]
        _=_:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i <;> rfl
    rw [hH]
    constructor
    · rintro ⟨w,hw⟩
      rw [hTuple w,cadMarkerOrderedRaw_exact] at hw
      have hc:w 0=P.c z:=by
        have H:=P.hRight (concatAmbient (P.y z) (scalarPoint (w 0))) hw.1
          (concatAmbient (P.y z) (scalarPoint (P.c z))) (P.hRc z) (fun i=>by simp [concatAmbient_cast])
        have H':=congrArg (fun v=>v (Fin.last m)) H
        simpa [concatAmbient_last] using H'
      have hz:(w 1)=orderedMarkerHeight (P.D z) η j:=(hG z _).mp hw.2.1
      rw [hc,hz] at hw
      simpa [orderedMarkerHeight,nextMarkerHeight,hR z] using hw.2.2
    · intro hh
      let w:Ambient 2:=scalarGraphPoint (P.c z) (orderedMarkerHeight (P.D z) η j)
      refine ⟨w,?_⟩
      rw [hTuple w,cadMarkerOrderedRaw_exact]
      refine ⟨?_,?_,?_⟩
      · simpa [w,scalarGraphPoint] using P.hRc z
      · simpa [w,scalarGraphPoint] using (hG z _).mpr rfl
      · simpa [w,scalarGraphPoint,orderedMarkerHeight,nextMarkerHeight,hR z] using hh

end
end R604
