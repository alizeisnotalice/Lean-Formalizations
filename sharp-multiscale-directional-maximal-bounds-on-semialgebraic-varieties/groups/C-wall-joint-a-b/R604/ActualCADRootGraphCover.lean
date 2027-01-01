module
public import R604.ActualFiniteFiberActiveAtom

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_cad_root_graph_one_base {n s D:ℕ}(A:SAExpr n)
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (hA:CADCellInvariant (cadProjectionFamily (D:=D) F) A):
    ∃L:Finset (SAExpr (n+1)),L.card≤s*(D+1)*D∧
      (∀B∈L,lastCoordinateGraph B.denotation∧CADCellInvariant F B∧B.size≤A.size+2+s*(D+1)*(2*D+2)∧
        B.degree≤max A.degree (2*D+1))∧
      ∀y:Ambient n,∀t:ℝ,A.holds y→t∈cadRealRootUnion (D:=D) F y→∃B∈L,B.holds (concatAmbient y (scalarPoint t)):=by
  obtain ⟨hNonempty,hConn,hSigns⟩:=hA
  obtain ⟨x0,hx0⟩:=hNonempty
  let x:A.denotation:=⟨x0,hx0⟩
  have hC:∀u∈A.denotation,∀v∈A.denotation,CADSameProjectionZeroPattern (D:=D) F u v:=by
    intro u hu v hv i
    have H:=hSigns i u hu v hv
    exact ⟨sameRealSign_zero_right H,sameRealSign_zero_right (sameRealSign_symm H)⟩
  let N:ℕ:=(cadRealRootUnion (D:=D) F x.val).card
  have hN:∀y:A.denotation,(cadRealRootUnion (D:=D) F y.val).card=N:=fun y=>cadRootUnion_card_constant F hF A.denotation hC hConn y x
  have hND:N≤s*(D+1)*D:=cadRealRootUnion_card F hF x.val
  let L:Finset (SAExpr (n+1)):=(Finset.range N).image (fun k=>cadLiftStackFormula (D:=D) A F x.val k true)
  refine ⟨L,Finset.card_image_le.trans (by simpa using hND),?_,?_⟩
  · intro B hB
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hB
    have hK:k<N:=Finset.mem_range.mp hk
    have hLabel:CADValidStackLabel N k true:=⟨hK.le,fun _=>hK⟩
    have hEq:=cadLiftStackFormula_exact A F hF hC hN hConn x k true hLabel
    have hb:=cadLiftStackFormula_bound A F hF x.val k true
    have hp:=cadLiftStackFormula_projection A F hF hC hN hConn x k true hLabel
    refine ⟨?_,⟨?_,?_,?_⟩,hb.1,hb.2⟩
    · intro z hz w hw hBase
      let y:=parameterBase z
      have hY:y=parameterBase w:=by ext i;exact hBase i
      have hZ:concatAmbient y (scalarPoint (z (Fin.last n)))=z:=parameterBase_last_concat z
      have hW:concatAmbient y (scalarPoint (w (Fin.last n)))=w:=by rw [hY];exact parameterBase_last_concat w
      rw [←hZ] at hz
      rw [←hW] at hw
      have hy:A.holds y:=(hp y).mp ⟨_,hz⟩
      let y':A.denotation:=⟨y,hy⟩
      have hRZ:= (cadThomStackFormula_exact F hF A.denotation hC hN hConn x y' k true hLabel (z (Fin.last n))).mp hz.2
      have hRW:= (cadThomStackFormula_exact F hF A.denotation hC hN hConn x y' k true hLabel (w (Fin.last n))).mp hw.2
      have hK':k<(cadRealRootUnion (D:=D) F y).card:=by rw [hN y'];exact hK
      have hZeq: z (Fin.last n)=rankedRootValue _ k:=(cadFiberStackSet_root hK' _).mp hRZ
      have hWeq: w (Fin.last n)=rankedRootValue _ k:=(cadFiberStackSet_root hK' _).mp hRW
      rw [←hZ,←hW,hZeq,hWeq]
    · obtain ⟨t,ht⟩:=(hp x.val).mpr x.property
      exact ⟨concatAmbient x.val (scalarPoint t),ht⟩
    · rw [hEq]
      exact cadStackSet_preconnected F hF A.denotation hC hN hConn k true hLabel
    · intro i z hz w hw
      exact cadLiftStackFormula_sign_invariant A F hF hC hN hConn x k true hLabel i hz hw
  · intro y t hy ht
    let y':A.denotation:=⟨y,hy⟩
    let T:=cadRealRootUnion (D:=D) F y
    let k:=realRootRank T t
    have hK:k<N:=by rw [←hN y'];exact realRootRank_lt_card ht
    have hLabel:CADValidStackLabel N k true:=⟨hK.le,fun _=>hK⟩
    refine ⟨cadLiftStackFormula (D:=D) A F x.val k true,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hK,rfl⟩,?_⟩
    change concatAmbient y (scalarPoint t)∈(cadLiftStackFormula (D:=D) A F x.val k true).denotation
    rw [cadLiftStackFormula_exact A F hF hC hN hConn x k true hLabel]
    exact Set.mem_iUnion.mpr ⟨y',t,⟨rfl,decide_eq_true ht⟩,rfl⟩

end
end R604
