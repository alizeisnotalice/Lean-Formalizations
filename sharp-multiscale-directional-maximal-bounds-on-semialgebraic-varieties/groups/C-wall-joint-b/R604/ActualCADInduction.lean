module
public import R604.PublicPaperVocabulary
public import R604.ActualCADLiftBaseCover

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadProjectionBudget

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadStackCountBudget
-- Source declaration relocated unchanged to PublicPaperVocabulary: cadStackSizeCost

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadBudget

theorem cadProjectionBudget_card {s M:ℕ}(hs:s≤M):
    Fintype.card (CADProjectionIndex s M)≤cadProjectionBudget M:=by
  rw [cadProjectionFamily_card]
  unfold cadProjectionBudget
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_right _ _)
  gcongr

/-- A finite cover by genuine nonempty preconnected polynomial sign cells,
with full formula sizes and degrees bounded. No CAD theorem is an assumption. -/
def CADBoundedCover {n:ℕ}{I:Type*}
    (F:I→MvPolynomial (Fin n) ℝ)(B:ℕ)(L:Finset (SAExpr n)):Prop:=
  L.card≤B∧
  (∀A∈L,CADCellInvariant F A∧A.size≤B∧A.degree≤B)∧
  ∀x:Ambient n,∃A∈L,A.holds x

theorem actual_cad_bounded_cover (n M s:ℕ)(hs:s≤M)
    (F:Fin s→MvPolynomial (Fin n) ℝ)(hF:∀i,(F i).totalDegree≤M):
    ∃L:Finset (SAExpr n),CADBoundedCover F (cadBudget n M) L:=by
  induction n generalizing M s with
  | zero=>
    let L:Finset (SAExpr 0):={.truth}
    refine ⟨L,by simp [L,cadBudget],?_,?_⟩
    · intro A hA
      have HA:A=.truth:=Finset.mem_singleton.mp hA
      subst A
      refine ⟨⟨⟨0,trivial⟩,?_,?_⟩,by simp [SAExpr.size,cadBudget],by simp [SAExpr.degree,cadBudget]⟩
      · apply Set.Subsingleton.isPreconnected
        intro a ha b hb
        ext i
        exact Fin.elim0 i
      · intro i x hx y hy
        have H:x=y:=by ext j;exact Fin.elim0 j
        rw [H]
        exact sameRealSign_refl _
    · intro x
      exact ⟨.truth,Finset.mem_singleton_self _,trivial⟩
  | succ n ih=>
    let I:=CADProjectionIndex s M
    let Q:=cadProjectionBudget M
    let e:=Fintype.equivFin I
    let P:Fin (Fintype.card I)→MvPolynomial (Fin n) ℝ:=
      fun j=>cadProjectionFamily (D:=M) F (e.symm j)
    have hP:∀i,(P i).totalDegree≤Q:=by
      intro i
      exact (cadProjectionFamily_degree F hF (e.symm i)).trans
        (by unfold Q cadProjectionBudget;omega)
    obtain ⟨L,hLcard,hLprop,hLcover⟩:=ih Q _ (cadProjectionBudget_card hs) P hP
    let B:=cadBudget n Q
    have hLift : ∀A:L, ∃G:Finset (SAExpr (n+1)),
      G.card≤2*(s*(M+1)*M+1)∧
      (∀C∈G,CADCellInvariant F C∧C.size≤A.val.size+2+s*(M+1)*(2*M+2)∧
        C.degree≤max A.val.degree (2*M+1)∧
        ∀y:Ambient n,(∃t:ℝ,C.holds (concatAmbient y (scalarPoint t)))↔A.val.holds y)∧
      (∀y:Ambient n,∀t:ℝ,A.val.holds y→∃C∈G,C.holds (concatAmbient y (scalarPoint t))):=by
      intro A
      have hA:CADCellInvariant (cadProjectionFamily (D:=M) F) A.val:=by
        have H:=(hLprop A.val A.property).1
        refine ⟨H.1,H.2.1,?_⟩
        intro i x hx y hy
        have H':=H.2.2 (e i) x hx y hy
        simpa [P] using H'
      exact actual_cad_lift_one_base A.val F hF hA
    choose G hGcard hGprop hGcover using hLift
    let C:=L.attach.biUnion G
    refine ⟨C,?_,?_,?_⟩
    · have hLocal:∀A:L,(G A).card≤cadStackCountBudget M:=by
        intro A
        apply (hGcard A).trans
        unfold cadStackCountBudget
        gcongr
      have HC:C.card≤L.card*cadStackCountBudget M:=by
        apply Finset.card_biUnion_le.trans
        calc
          _≤∑ _∈L.attach,cadStackCountBudget M:=Finset.sum_le_sum (fun A _=>hLocal A)
          _=L.card*cadStackCountBudget M:=by simp
      exact (HC.trans (Nat.mul_le_mul_right _ hLcard)).trans (by
        change B*cadStackCountBudget M≤B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        omega)
    · intro A hA
      obtain ⟨X,hX,hAG⟩:=Finset.mem_biUnion.mp hA
      have H:=hGprop X A hAG
      have hx:=hLprop X.val X.property
      have hcost:s*(M+1)*(2*M+2)≤M*(M+1)*(2*M+2):=by gcongr
      refine ⟨H.1,?_,?_⟩
      · apply H.2.1.trans
        change X.val.size+2+s*(M+1)*(2*M+2)≤
          B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        have hB:X.val.size≤B:=hx.2.1
        unfold cadStackSizeCost
        omega
      · apply H.2.2.1.trans
        change max X.val.degree (2*M+1)≤
          B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        have hB:X.val.degree≤B:=hx.2.2
        exact max_le (by omega) (by omega)
    · intro z
      let y:=parameterBase z
      let t:=z (Fin.last n)
      obtain ⟨A,hA,hy⟩:=hLcover y
      let a:L:=⟨A,hA⟩
      obtain ⟨K,hK,h⟩:=hGcover a y t hy
      refine ⟨K,Finset.mem_biUnion.mpr ⟨a,Finset.mem_attach _ _,hK⟩,?_⟩
      have H:concatAmbient y (scalarPoint t)=z:=parameterBase_last_concat z
      exact H▸h

end
end R604
