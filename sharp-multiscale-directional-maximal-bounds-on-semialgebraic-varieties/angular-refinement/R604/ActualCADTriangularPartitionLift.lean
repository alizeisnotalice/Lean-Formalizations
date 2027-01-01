module
public import R604.ActualCADTriangularEquations

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Lift a single nonempty, connected, sign-invariant projection cell.
The resulting finite family has a polynomial number of actual connected
sign-invariant output cells, with exact base projection and cylinder cover. -/
theorem actual_cad_triangular_partition_lift_one_base {n s D J:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (hA:CADCellInvariant (cadProjectionFamily (D:=D) F) A)
    (chart:CADTriangularChart A.denotation J):
    ∃L:Finset (SAExpr (n+1)),
      L.card≤2*(s*(D+1)*D+1)∧
      (∀B∈L,CADCellInvariant F B ∧ Nonempty (CADTriangularChart B.denotation (max J (2*D))) ∧ B.size≤A.size+2+s*(D+1)*(2*D+2)∧
        B.degree≤max A.degree (2*D+1)∧
        ∀y:Ambient n,(∃t:ℝ,B.holds (concatAmbient y (scalarPoint t)))↔A.holds y)∧
      (∀y:Ambient n,∀t:ℝ,A.holds y→∃B∈L,B.holds (concatAmbient y (scalarPoint t)))∧
      (∀B∈L,∀B'∈L,∀z:Ambient (n+1), B.holds z→B'.holds z→B=B'):=by
  obtain ⟨hNonempty,hConn,hSigns⟩:=hA
  obtain ⟨x0,hx0⟩:=hNonempty
  let x:A.denotation:=⟨x0,hx0⟩
  have hC:∀u∈A.denotation,∀v∈A.denotation,CADSameProjectionZeroPattern (D:=D) F u v:=by
    intro u hu v hv i
    have H:=hSigns i u hu v hv
    exact ⟨sameRealSign_zero_right H,sameRealSign_zero_right (sameRealSign_symm H)⟩
  let N:ℕ:=(cadRealRootUnion (D:=D) F x.val).card
  have hN:∀y:A.denotation,(cadRealRootUnion (D:=D) F y.val).card=N:=
    fun y=>cadRootUnion_card_constant F hF A.denotation hC hConn y x
  have hND:N≤s*(D+1)*D:=cadRealRootUnion_card F hF x.val
  let L:Finset (SAExpr (n+1)):=(cadValidLabelSet N).image
    (fun l=>cadLiftStackFormula (D:=D) A F x.val l.1 l.2)
  refine ⟨L,?_,?_,?_,?_⟩
  · exact Finset.card_image_le.trans ((cadValidLabelSet_card N).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hND 1)))
  · intro B hB
    obtain ⟨⟨k,b⟩,hl,rfl⟩:=Finset.mem_image.mp hB
    have hk:CADValidStackLabel N k b:=(cadValidLabelSet_exact N k b).mp hl
    have hEq:=cadLiftStackFormula_exact A F hF hC hN hConn x k b hk
    have hb:=cadLiftStackFormula_bound A F hF x.val k b
    have hp:=cadLiftStackFormula_projection A F hF hC hN hConn x k b hk
    refine ⟨⟨?_,?_,?_⟩,?_,hb.1,hb.2,hp⟩
    · obtain ⟨t,ht⟩:=(hp x.val).mpr x.property
      exact ⟨concatAmbient x.val (scalarPoint t),ht⟩
    · rw [hEq]
      exact cadStackSet_preconnected F hF A.denotation hC hN hConn k b hk
    · intro i z hz w hw
      exact cadLiftStackFormula_sign_invariant A F hF hC hN hConn x k b hk i hz hw
    · rw [hEq]
      cases b with
      | false=>exact ⟨actual_cad_triangular_sector_lift F hF A.denotation hC hN chart k hk.1⟩
      | true=>exact ⟨actual_cad_triangular_root_lift F hF A.denotation hC hN hConn chart k (hk.2 rfl)⟩
  · intro y t hy
    let y':A.denotation:=⟨y,hy⟩
    let T:=cadRealRootUnion (D:=D) F y
    let k:=realRootRank T t
    let b:=decide (t∈T)
    have hK:k≤N:=by
      rw [←hN y']
      exact Finset.card_filter_le _ _
    have hLabel:CADValidStackLabel N k b:=by
      refine ⟨hK,?_⟩
      intro hb
      have ht:t∈T:=of_decide_eq_true hb
      rw [←hN y']
      exact realRootRank_lt_card ht
    have hL:(k,b)∈cadValidLabelSet N:=(cadValidLabelSet_exact N k b).mpr hLabel
    refine ⟨cadLiftStackFormula (D:=D) A F x.val k b,Finset.mem_image.mpr ⟨(k,b),hL,rfl⟩,?_⟩
    change concatAmbient y (scalarPoint t)∈(cadLiftStackFormula (D:=D) A F x.val k b).denotation
    rw [cadLiftStackFormula_exact A F hF hC hN hConn x k b hLabel]
    exact Set.mem_iUnion.mpr ⟨y',t,⟨rfl,rfl⟩,rfl⟩

  · intro B hB B' hB' z hz hz'
    obtain ⟨⟨k,b⟩,hl,rfl⟩:=Finset.mem_image.mp hB
    obtain ⟨⟨k',b'⟩,hl',rfl⟩:=Finset.mem_image.mp hB'
    have hk:CADValidStackLabel N k b:=(cadValidLabelSet_exact N k b).mp hl
    have hk':CADValidStackLabel N k' b':=(cadValidLabelSet_exact N k' b').mp hl'
    change z∈(cadLiftStackFormula (D:=D) A F x.val k b).denotation at hz
    change z∈(cadLiftStackFormula (D:=D) A F x.val k' b').denotation at hz'
    rw [cadLiftStackFormula_exact A F hF hC hN hConn x k b hk] at hz
    rw [cadLiftStackFormula_exact A F hF hC hN hConn x k' b' hk'] at hz'
    obtain ⟨u,t,ht,he⟩:=Set.mem_iUnion.mp hz
    obtain ⟨v,r,hr,he'⟩:=Set.mem_iUnion.mp hz'
    have H:concatAmbient u.val (scalarPoint t)=concatAmbient v.val (scalarPoint r):=he.trans he'.symm
    obtain ⟨huv,htr⟩:=concatAmbient_injective_pair H
    have htR:t=r:=congrArg (fun q:Ambient 1=>q 0) htr
    have hu:u=v:=Subtype.ext huv
    subst v;subst r
    have hK:k=k':=ht.1.symm.trans hr.1
    have hB:b=b':=ht.2.symm.trans hr.2
    subst k';subst b'
    rfl

end
end R604
