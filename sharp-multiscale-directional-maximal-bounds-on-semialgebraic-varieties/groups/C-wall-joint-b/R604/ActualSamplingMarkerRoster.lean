module
public import R604.ActualSamplingRootGraphCover

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

/-- A single roster of at most polynomial(D)*(r+1) actual marker
graphs, for all finite prepared labels simultaneously. Each root
graph belongs to only one sampled frequency, regardless of how the
nearest marker is selected. Sentinel graphs are kept separately. -/
theorem actual_sampling_marker_roster {m n s E r:ℕ}{α:Type*}
    (V:Fin s→Set (Ambient m))(S:Fin s→Ambient m→Set ℝ)
    (X:Fin s→ℕ→Ambient m→ℝ→Ambient n)(A:Fin s→ℕ→SAExpr ((m+1)+n))
    (hAS:∀i j,(A i j).size≤E)(hAD:∀i j,(A i j).degree≤E)
    (hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t)
    (y:α→Ambient m)(hy:∀z i,y z∈V i)
    (a c:α→ℝ)(D:∀z,Fin s→FiberChainData n (a z) (c z))(hac:∀z,a z<c z)
    (hDom:∀z i,S i (y z)=Ioo (a z) (c z))
    (hX:∀z i j,j≤(D z i).b→∀u∈Ioo (a z) (c z),X i j (y z) u=(D z i).X j u)
    (Aleft Aright:SAExpr (m+1))(hLeft:lastCoordinateGraph Aleft.denotation)(hRight:lastCoordinateGraph Aright.denotation)
    (hLS:Aleft.size≤E)(hLD:Aleft.degree≤E)(hRS:Aright.size≤E)(hRD:Aright.degree≤E)
    (hLa:∀z,Aleft.holds (concatAmbient (y z) (scalarPoint (a z))))
    (hRc:∀z,Aright.holds (concatAmbient (y z) (scalarPoint (c z))))
    (R:Fin r→Ambient n)(hFin:∀z i,(actualFiberMarkers (D z) (R i)).Finite):
    ∃L:Finset (SAExpr (m+1)),
      L.card≤(2*s*r+2)*((markerRootBudgetPoly m n).eval E+E+1)∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤(markerRootBudgetPoly m n).eval E+E+1∧
        B.degree≤(markerRootBudgetPoly m n).eval E+E+1)∧
      ∀z,∀e∈actualSampleMarkerSet (D z) R,∃B∈L,B.holds (concatAmbient (y z) (scalarPoint e)):=by
  have H:∀k:Fin r×Fin s×Fin 2,∃L:Finset (SAExpr (m+1)),
      L.card≤(markerRootBudgetPoly m n).eval E∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤(markerRootBudgetPoly m n).eval E∧
        B.degree≤(markerRootBudgetPoly m n).eval E∧
        ∀y:Ambient m,∀t:ℝ,B.holds (concatAmbient y (scalarPoint t))→y∈V k.2.1∧t∈S k.2.1 y∧⟪R k.1,X k.2.1 k.2.2.val y t⟫_ℝ=0)∧
      ∀y∈V k.2.1,Set.Finite {t∈S k.2.1 y|⟪R k.1,X k.2.1 k.2.2.val y t⟫_ℝ=0}→
        ∀t∈S k.2.1 y,⟪R k.1,X k.2.1 k.2.2.val y t⟫_ℝ=0→∃B∈L,B.holds (concatAmbient y (scalarPoint t)):=
    fun k=>actual_sampling_root_graph_cover (V k.2.1) (S k.2.1) (X k.2.1 k.2.2.val) (A k.2.1 k.2.2.val)
      (hAS _ _) (hAD _ _) (hA _ _) (R k.1)
  choose G hGC hGP hCov using H
  let U:Finset (SAExpr (m+1)):=Finset.univ.biUnion G
  let L:=insert Aleft (insert Aright U)
  have hU:U.card≤2*s*r*(markerRootBudgetPoly m n).eval E:=by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun i _=>hGC i)).trans
    simp [Fintype.card_prod]
    ring_nf
    rfl
  have hL:L.card≤U.card+2:=(Finset.card_insert_le _ _).trans (by have H:=Finset.card_insert_le Aright U;omega)
  refine ⟨L,?_,?_,?_⟩
  · have H:=hL.trans (Nat.add_le_add_right hU 2)
    apply H.trans
    let K:ℕ:=(markerRootBudgetPoly m n).eval E+E+1
    have hK:1≤K:=by unfold K;omega
    have hR:(markerRootBudgetPoly m n).eval E≤K:=by unfold K;omega
    calc
      _≤2*s*r*K+2*K:=Nat.add_le_add (Nat.mul_le_mul_left _ hR) (by simpa using Nat.mul_le_mul_left 2 hK)
      _=_:=by unfold K;ring
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl|hb
    · exact ⟨hLeft,by omega,by omega⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ⟨hRight,by omega,by omega⟩
    obtain ⟨k,hk,hkB⟩:=Finset.mem_biUnion.mp hb
    obtain ⟨h1,h2,h3,_⟩:=hGP k B hkB
    exact ⟨h1,by omega,by omega⟩
  · intro z e he
    rcases he with he|he|he
    · rw [he];exact ⟨Aleft,Finset.mem_insert_self _ _,hLa z⟩
    · rw [he];exact ⟨Aright,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hRc z⟩
    obtain ⟨k,hk⟩:=mem_iUnion.mp he
    obtain ⟨heJ,i,j,hj,hZero⟩:=hk
    let j':Fin 2:=⟨j,by omega⟩
    have hjb:j≤(D z i).b:=hj.trans (min_le_left _ _)
    have hFin':Set.Finite {t∈S i (y z)|⟪R k,X i j (y z) t⟫_ℝ=0}:=(hFin z k).subset (by
      rintro u ⟨hu,hz⟩
      rw [hDom z i] at hu
      refine ⟨hu,i,j,hj,?_⟩
      rw [chainExtended_agrees (D z i) (hac z) j hjb hu,←hX z i j hjb u hu]
      exact hz)
    have h0:⟪R k,X i j (y z) e⟫_ℝ=0:=by
      rw [hX z i j hjb e heJ,←chainExtended_agrees (D z i) (hac z) j hjb heJ]
      exact hZero
    obtain ⟨B,hB,hBe⟩:=hCov (k,i,j') (y z) (hy z i) hFin' e (by rw [hDom];exact heJ) h0
    refine ⟨B,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_),hBe⟩
    exact Finset.mem_biUnion.mpr ⟨(k,i,j'),Finset.mem_univ _,hB⟩

end
end R604
