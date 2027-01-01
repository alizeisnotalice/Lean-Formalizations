module
public import R604.ActualSamplingPhysicalFamilies
public import R604.ActualFarTranslationClosed

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def markerRootBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadFiniteFiberGraphBudgetPoly m).comp (cadMarkerAffineBudgetPoly m n)

def markerInnerFunctional {n:ℕ}(η:Ambient n):Ambient n→ₗ[ℝ] ℝ where
  toFun v:=⟪η,v⟫_ℝ
  map_add' x y:=by simp [inner_add_right]
  map_smul' a x:=by simp [real_inner_smul_right]

/-- For any fixed sample frequency, the actual zeros of a joint
semialgebraic vector column are covered by a polynomially bounded
roster of genuine single-valued real root graphs. No infinite
degenerate fiber is treated as finite or sampled discretely. -/
theorem actual_sampling_root_graph_cover {m n E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:Ambient m→ℝ→Ambient n)
    (A:SAExpr ((m+1)+n))(hAS:A.size≤E)(hAD:A.degree≤E)
    (hA:∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      A.holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X y t)
    (η:Ambient n):
    ∃L:Finset (SAExpr (m+1)),L.card≤(markerRootBudgetPoly m n).eval E∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤(markerRootBudgetPoly m n).eval E∧
        B.degree≤(markerRootBudgetPoly m n).eval E∧
        ∀y:Ambient m,∀t:ℝ,B.holds (concatAmbient y (scalarPoint t))→y∈V∧t∈S y∧⟪η,X y t⟫_ℝ=0)∧
      ∀y∈V,Set.Finite {t∈S y|⟪η,X y t⟫_ℝ=0}→
        ∀t∈S y,⟪η,X y t⟫_ℝ=0→∃B∈L,B.holds (concatAmbient y (scalarPoint t)):=by
  obtain ⟨G,hGS,hGD,hG⟩:=actual_affine_column_graph_quantitative V S X A hAS hAD hA (markerInnerFunctional η) 0
  let E':=(cadExistBlockBudgetPoly (m+2) n).eval (E+2)
  let T:MvPolynomial (Fin (m+1)) ℝ:=MvPolynomial.X (Fin.last m)
  let Z:=G.subst (cadGraphSubstTwo T 0)
  have hT:T.totalDegree≤1:=by simp [T]
  have hZS:Z.size≤E':=by simpa [Z,SAExpr.subst_size] using hGS
  have hZD:Z.degree≤E':=(SAExpr.subst_degree _ (cadGraphSubstTwo_degree T 0 hT (by simp)) G).trans (by simpa using hGD)
  have hZ:∀y:Ambient m,∀t:ℝ,Z.holds (concatAmbient y (scalarPoint t))↔y∈V∧t∈S y∧⟪η,X y t⟫_ℝ=0:=by
    intro y t
    have he:concatAmbient y (scalarPoint t)=cadTuplePoint y ![t]:=by
      unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
    rw [he]
    unfold Z
    rw [cadGraphSubstTwo_exact]
    have hTe:saEval T (cadTuplePoint y ![t])=t:=by
      rw [←he];simp [T,saEval,concatAmbient_last]
    rw [hTe,show saEval (0:MvPolynomial (Fin (m+1)) ℝ) (cadTuplePoint y ![t])=0 by simp [saEval]]
    change cadTuplePoint y ![t,0]∈G.denotation↔_
    rw [hG,parameterizedScalarGraphOn_tuple_exact]
    simp [markerInnerFunctional,eq_comm]
  obtain ⟨L,hLC,hLP,hCov⟩:=actual_quantitative_finite_fiber_root_graphs Z hZS hZD
  have hB:(markerRootBudgetPoly m n).eval E=(cadFiniteFiberGraphBudgetPoly m).eval E':=by
    simp [markerRootBudgetPoly,cadMarkerAffineBudgetPoly,E',Polynomial.eval_comp]
  refine ⟨L,by rw [hB];exact hLC,?_,?_⟩
  · intro B hB'
    have H:=hLP B hB'
    rw [hB]
    exact ⟨H.1,H.2.2.1,H.2.2.2,fun y t ht=>(hZ y t).mp (H.2.1 ht)⟩
  · intro y hy hFin t ht hη
    have hEq:{u:ℝ|Z.holds (concatAmbient y (scalarPoint u))}={u∈S y|⟪η,X y u⟫_ℝ=0}:=by
      ext u
      exact (hZ y u).trans (by simp [hy])
    exact hCov y (hEq.symm ▸ hFin) t ((hZ y t).mpr ⟨hy,ht,hη⟩)

end
end R604
