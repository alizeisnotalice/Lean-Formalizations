module
public import R604.ActualCADTriangularPartitionLift

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

/-- A finite cover by genuine nonempty preconnected polynomial sign cells,
with full formula sizes and degrees bounded. No CAD theorem is an assumption. -/
def CADTriangularBoundedPartition {n:ℕ}{I:Type*}
    (F:I→MvPolynomial (Fin n) ℝ)(B:ℕ)(L:Finset (SAExpr n)):Prop:=
  L.card≤B∧
  (∀A∈L,CADCellInvariant F A∧Nonempty (CADTriangularChart A.denotation B)∧A.size≤B∧A.degree≤B)∧
  (∀x:Ambient n,∃A∈L,A.holds x)∧
  (∀A∈L,∀B∈L,∀x:Ambient n,A.holds x→B.holds x→A=B)

theorem actual_cad_triangular_bounded_partition (n M s:ℕ)(hs:s≤M)
    (F:Fin s→MvPolynomial (Fin n) ℝ)(hF:∀i,(F i).totalDegree≤M):
    ∃L:Finset (SAExpr n),CADTriangularBoundedPartition F (cadBudget n M) L:=by
  induction n generalizing M s with
  | zero=>
    let L:Finset (SAExpr 0):={.truth}
    refine ⟨L,by simp [L,cadBudget],?_,?_,?_⟩
    · intro A hA
      have HA:A=.truth:=Finset.mem_singleton.mp hA
      subst A
      refine ⟨⟨⟨0,trivial⟩,?_,?_⟩,?_,by simp [SAExpr.size,cadBudget],by simp [SAExpr.degree,cadBudget]⟩
      · apply Set.Subsingleton.isPreconnected
        intro a ha b hb
        ext i
        exact Fin.elim0 i
      · intro i x hx y hy
        have H:x=y:=by ext j;exact Fin.elim0 j
        rw [H]
        exact sameRealSign_refl _
      · refine ⟨{chart:={
          m := 0
          e := Function.Embedding.refl _
          U := Set.univ
          openU := isOpen_univ
          nonemptyU := ⟨0, Set.mem_univ _⟩
          f := id
          range_eq := ?_
          inverse_coordinates := ?_
          analytic_coordinates := ?_ },eqn:=fun i=>Fin.elim0 i,degree_bound:=fun i=>Fin.elim0 i,simple_owned:=fun i=>Fin.elim0 i}⟩
        · simp [SAExpr.denotation,SAExpr.holds]
        · intro x hx;ext i;exact Fin.elim0 i
        · intro x hx i; exact Fin.elim0 i
    · intro x
      exact ⟨.truth,Finset.mem_singleton_self _,trivial⟩
    · intro A hA B hB x hx hy
      exact (Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm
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
    obtain ⟨L,hLcard,hLprop,hLcover,hLunique⟩:=ih Q _ (cadProjectionBudget_card hs) P hP
    let B:=cadBudget n Q
    have hLift : ∀A:L, ∃G:Finset (SAExpr (n+1)),
      G.card≤2*(s*(M+1)*M+1)∧
      (∀C∈G,CADCellInvariant F C∧Nonempty (CADTriangularChart C.denotation (max B (2*M)))∧C.size≤A.val.size+2+s*(M+1)*(2*M+2)∧
        C.degree≤max A.val.degree (2*M+1)∧
        ∀y:Ambient n,(∃t:ℝ,C.holds (concatAmbient y (scalarPoint t)))↔A.val.holds y)∧
      (∀y:Ambient n,∀t:ℝ,A.val.holds y→∃C∈G,C.holds (concatAmbient y (scalarPoint t)))∧
      (∀B∈G,∀B'∈G,∀z:Ambient (n+1),B.holds z→B'.holds z→B=B'):=by
      intro A
      have hA:CADCellInvariant (cadProjectionFamily (D:=M) F) A.val:=by
        have H:=(hLprop A.val A.property).1
        refine ⟨H.1,H.2.1,?_⟩
        intro i x hx y hy
        have H':=H.2.2 (e i) x hx y hy
        simpa [P] using H'
      exact actual_cad_triangular_partition_lift_one_base A.val F hF hA (Classical.choice (hLprop A.val A.property).2.1)
    choose G hGcard hGprop hGcover hGunique using hLift
    let C:=L.attach.biUnion G
    refine ⟨C,?_,?_,?_,?_⟩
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
      have hBound:max B (2*M)≤cadBudget (n+1) M:=by
        change max B (2*M)≤B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        exact max_le (by omega) (by omega)
      refine ⟨H.1,⟨(Classical.choice H.2.1).weaken hBound⟩,?_,?_⟩
      · apply H.2.2.1.trans
        change X.val.size+2+s*(M+1)*(2*M+2)≤
          B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        have hB:X.val.size≤B:=hx.2.2.1
        unfold cadStackSizeCost
        omega
      · apply H.2.2.2.1.trans
        change max X.val.degree (2*M+1)≤
          B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1
        have hB:X.val.degree≤B:=hx.2.2.2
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

    · intro A hA B hB z hz hz'
      obtain ⟨X,hX,hAG⟩:=Finset.mem_biUnion.mp hA
      obtain ⟨Y,hY,hBG⟩:=Finset.mem_biUnion.mp hB
      let y:=parameterBase z
      let t:=z (Fin.last n)
      have H:concatAmbient y (scalarPoint t)=z:=parameterBase_last_concat z
      have hx:X.val.holds y:=(hGprop X A hAG).2.2.2.2 y |>.mp ⟨t,H.symm▸hz⟩
      have hy:Y.val.holds y:=(hGprop Y B hBG).2.2.2.2 y |>.mp ⟨t,H.symm▸hz'⟩
      have he:X=Y:=Subtype.ext (hLunique X.val X.property Y.val Y.property y hx hy)
      subst Y
      exact hGunique X A hAG B hBG z hz hz'

end
end R604
