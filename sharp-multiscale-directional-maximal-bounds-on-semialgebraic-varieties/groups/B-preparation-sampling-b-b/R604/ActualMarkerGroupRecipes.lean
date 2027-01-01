module
public import R604.ActualMarkerZeroAndPadding

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def nearGroupRecipeBudget (m n E:ℕ):ℕ:=(cadNearVectorBudgetPoly m n).eval E+1+2*n

theorem actual_near_group_recipe {m n s E:ℕ}(b:Fin s→ℕ)
    (V:Fin s→Set (Ambient m))(S:Fin s→Ambient m→Set ℝ)
    (X:Fin s→ℕ→Ambient m→ℝ→Ambient n)(A:Fin s→ℕ→SAExpr ((m+1)+n))
    (hAS:∀i j,(A i j).size≤E)(hAD:∀i j,(A i j).degree≤E)
    (hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t)
    (G:SAExpr (m+1))(hG:lastCoordinateGraph G.denotation)(hGS:G.size≤E)(hGD:G.degree≤E):
    ∃B:Fin (s*n)→SAExpr (m+n),
      (∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤nearGroupRecipeBudget m n E∧(B j).degree≤nearGroupRecipeBudget m n E)∧
      ∀y:Ambient m,∀e:ℝ,(∀i,y∈V i∧e∈S i y)→G.holds (concatAmbient y (scalarPoint e))→
        ∀j:Fin (s*n),(B j).holds (concatAmbient y
          (markerPaddedVector (fun k:Fin (b (finProdFinEquiv.symm j).1+1)=>X (finProdFinEquiv.symm j).1 k.val y e)
            (finProdFinEquiv.symm j).2)):=by
  have H:∀i:Fin s,∀k:Fin n,∃B:SAExpr (m+n),
      cadVectorFiberGraph (n:=m) (m:=n) B∧B.size≤nearGroupRecipeBudget m n E∧B.degree≤nearGroupRecipeBudget m n E∧
      ∀y:Ambient m,∀e:ℝ,y∈V i∧e∈S i y→G.holds (concatAmbient y (scalarPoint e))→
        B.holds (concatAmbient y (markerPaddedVector (fun j:Fin (b i+1)=>X i j.val y e) k)):=by
    intro i k
    by_cases hk:k.val<b i+1
    · obtain ⟨B,hB,hBS,hBD,hExact⟩:=actual_marker_near_vector_graph (V i) (S i) (X i k.val) (A i k.val)
        (hAS i _) (hAD i _) (hA i _) G hGS hGD hG
      refine ⟨B,hB,by unfold nearGroupRecipeBudget;omega,by unfold nearGroupRecipeBudget;omega,?_⟩
      intro y e hy he
      unfold markerPaddedVector
      rw [dif_pos hk]
      exact (hExact y _).mpr ⟨e,he,hy.1,hy.2,rfl⟩
    · have H:=cadZeroVectorGraph_bound m n
      refine ⟨cadZeroVectorGraph m n,cadZeroVectorGraph_single m n,by unfold nearGroupRecipeBudget;omega,
        by unfold nearGroupRecipeBudget;omega,?_⟩
      intro y e hy he
      unfold markerPaddedVector
      rw [dif_neg hk]
      exact (cadZeroVectorGraph_exact m n y _).mpr rfl
  choose B hB hBS hBD hExact using H
  refine ⟨fun j=>B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,?_,?_⟩
  · intro j;exact ⟨hB _ _,hBS _ _,hBD _ _⟩
  · intro y e hy he j
    exact hExact _ _ y e (hy _) he

def farGroupRecipeBudget (m n s E:ℕ)(b:Fin s→ℕ):ℕ:=
  (∑i:Fin s,(cadFarVectorBudgetPoly m n (b i)).eval E)+1+2*n

theorem actual_far_group_recipe {m n s E:ℕ}(b:Fin s→ℕ)
    (Aleft Aright:SAExpr (m+1))(hLeft:lastCoordinateGraph Aleft.denotation)(hRight:lastCoordinateGraph Aright.denotation)
    (hLS:Aleft.size≤E)(hLD:Aleft.degree≤E)(hRS:Aright.size≤E)(hRD:Aright.degree≤E)
    (G:∀i:Fin s,SAExpr (FarWitnessDim m n (b i)))
    (hG:∀i,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n (b i))) (G i))
    (hGS:∀i,(G i).size≤E)(hGD:∀i,(G i).degree≤E):
    ∃B:Fin (s*n)→SAExpr (m+n),
      (∀j,cadVectorFiberGraph (n:=m) (m:=n) (B j)∧(B j).size≤farGroupRecipeBudget m n s E b∧(B j).degree≤farGroupRecipeBudget m n s E b)∧
      ∀y:Ambient m,∀a c:ℝ,Aleft.holds (concatAmbient y (scalarPoint a))→Aright.holds (concatAmbient y (scalarPoint c))→
      ∀w:∀i:Fin s,FarWitnessSlots n (b i)→ℝ,
        (∀i,(G i).holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint (w i))))→
        ∀j:Fin (s*n),(B j).holds (concatAmbient y (markerPaddedVector (farBasisRead (w (finProdFinEquiv.symm j).1) (Fin.last (b (finProdFinEquiv.symm j).1)))
          (finProdFinEquiv.symm j).2)):=by
  have H:∀i:Fin s,∀k:Fin n,∃B:SAExpr (m+n),
      cadVectorFiberGraph (n:=m) (m:=n) B∧B.size≤farGroupRecipeBudget m n s E b∧B.degree≤farGroupRecipeBudget m n s E b∧
      ∀y:Ambient m,∀a c:ℝ,Aleft.holds (concatAmbient y (scalarPoint a))→Aright.holds (concatAmbient y (scalarPoint c))→
        ∀w:FarWitnessSlots n (b i)→ℝ,(G i).holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))→
          B.holds (concatAmbient y (markerPaddedVector (farBasisRead w (Fin.last (b i))) k)):=by
    intro i k
    by_cases hk:k.val<b i+1
    · obtain ⟨B,hB,hBS,hBD,hExact⟩:=actual_marker_far_vector_graph Aleft Aright (G i) ⟨k.val,hk⟩
        hLeft hRight (hG i) hLS hLD hRS hRD (hGS i) (hGD i)
      have hK:(cadFarVectorBudgetPoly m n (b i)).eval E≤farGroupRecipeBudget m n s E b:=by
        unfold farGroupRecipeBudget
        have H:=Finset.single_le_sum (f:=fun i:Fin s=>(cadFarVectorBudgetPoly m n (b i)).eval E) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨B,hB,hBS.trans hK,hBD.trans hK,?_⟩
      intro y a c hl hr w hw
      unfold markerPaddedVector
      rw [dif_pos (show k.val<(Fin.last (b i)).val+1 from hk)]
      exact (hExact y _).mpr ⟨a,c,w,hl,hr,hw,rfl⟩
    · have H:=cadZeroVectorGraph_bound m n
      refine ⟨cadZeroVectorGraph m n,cadZeroVectorGraph_single m n,by unfold farGroupRecipeBudget;omega,
        by unfold farGroupRecipeBudget;omega,?_⟩
      intro y a c hl hr w hw
      unfold markerPaddedVector
      rw [dif_neg (show ¬k.val<(Fin.last (b i)).val+1 from hk)]
      exact (cadZeroVectorGraph_exact m n y _).mpr rfl
  choose B hB hBS hBD hExact using H
  refine ⟨fun j=>B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,?_,?_⟩
  · intro j;exact ⟨hB _ _,hBS _ _,hBD _ _⟩
  · intro y a c hl hr w hw j
    exact hExact _ _ y a c hl hr _ (hw _)

end
end R604
