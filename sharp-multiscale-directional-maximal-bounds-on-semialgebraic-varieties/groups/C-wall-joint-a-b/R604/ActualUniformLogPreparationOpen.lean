module
public import R604.ActualOpenFiberQueries

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_uniform_log_preparation_open {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V){a c:ℝ}(hac:a<c)(hSub:Ioo a c⊆S y)
    (hNo:∀t∈Ioo a c,t∉cadUniformLogCut A hS hD y):
    (∀t∈Ioo a c,AnalyticAt ℝ (g y) t)∧
      ((∀t∈Ioo a c,g y t=0)∨((∀t∈Ioo a c,g y t≠0)∧∀t∈Ioo a c,
      |deriv (g y) t/g y t|≤20*((2*(D:ℝ))+1)^4/markerDistance a c t)):=by
  have hSA:SemialgebraicComplexity D (parameterizedScalarGraphOn V S g):=⟨A,hS,hD,ha⟩
  have hSection:=actual_semialgebraic_section hSA y
  rw [parameterizedScalarGraphOn_section hy] at hSection
  obtain ⟨T,hT,h0,hAna,hRel⟩:=actual_scalar_analytic_logder hSection
  obtain ⟨t₀,ht₀,hT0⟩:∃t∈Ioo a c,t∉T:=by
    have hInf:(Ioo a c).Infinite:=Set.Ioo_infinite hac
    by_contra! H
    exact hInf ((T.finite_toSet).subset H)
  have hNhd:∀t∈Ioo a c,S y∈𝓝 t:=fun t ht=>Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hSub
  have hDiff0:DifferentiableAt ℝ (g y) t₀:=(hAna t₀ (hSub ht₀) hT0).differentiableAt
  have hD0: (cadGraphDifferentiabilityQuery A hS hD).holds (concatAmbient y (scalarPoint t₀)):=
    (cadGraphDifferentiabilityQuery_exact_open A hS hD ha y hy t₀ (hNhd t₀ ht₀)).mpr hDiff0
  have hDiff:∀t∈Ioo a c,DifferentiableAt ℝ (g y) t:=by
    intro t ht
    apply (cadGraphDifferentiabilityQuery_exact_open A hS hD ha y hy t (hNhd t ht)).mp
    exact (cadUniformBooleanCut_constancy (cadGraphDifferentiabilityQuery A hS hD) y
      (ordConnected_Ioo) (fun u hu=>cadUniformLogCut_excludes_diff A hS hD y (hNo u hu)) ht₀ ht).mp hD0
  have hCont:ContinuousOn (g y) (Ioo a c):=fun t ht=>(hDiff t ht).continuousAt.continuousWithinAt
  have hZeroConst:∀t∈Ioo a c,g y t₀=0↔g y t=0:=by
    intro t ht
    exact (cadUniformLogZeroQuery_exact_open A hS hD ha y hy t₀ (hSub ht₀)).symm.trans
      ((cadUniformBooleanCut_constancy (cadUniformLogZeroQuery A hS hD) y ordConnected_Ioo
        (fun u hu=>cadUniformLogCut_excludes_zero A hS hD y (hNo u hu)) ht₀ ht).trans
        (cadUniformLogZeroQuery_exact_open A hS hD ha y hy t (hSub ht)))
  by_cases hz:g y t₀=0
  · have hAll:∀t∈Ioo a c,g y t=0:=fun t ht=>(hZeroConst t ht).mp hz
    refine ⟨?_,Or.inl hAll⟩
    intro t ht
    have hE:(fun _=>0)=ᶠ[𝓝 t]g y:=by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (hAll u hu).symm
    exact analyticAt_const.congr hE
  have hNon:∀t∈Ioo a c,g y t≠0:=fun t ht h=>hz ((hZeroConst t ht).mpr h)
  let Y:=concatAmbient y (scalarPoint t₀)
  have hP:A.holds (concatAmbient Y (scalarPoint (g y t₀))):=by
    change concatAmbient Y (scalarPoint (g y t₀))∈A.denotation
    rw [ha]
    have H:concatAmbient Y (scalarPoint (g y t₀))=cadTuplePoint (n:=n) (k:=2) y ![t₀,g y t₀]:=by
      unfold Y
      rw [cadTuplePoint_scalarGraph,concatAmbient_assoc_last]
      congr 2
      ext i;fin_cases i <;> rfl
    rw [H]
    exact (parameterizedScalarGraphOn_tuple_exact y _ _).mpr ⟨hy,hSub ht₀,rfl⟩
  have hSingle:∀z:ℝ,A.holds (concatAmbient Y (scalarPoint z))→z=g y t₀:=by
    intro z hz'
    have H:concatAmbient Y (scalarPoint z)=cadTuplePoint y ![t₀,z]:=by
      unfold Y
      rw [cadTuplePoint_scalarGraph,concatAmbient_assoc_last]
      congr 2
      ext i;fin_cases i <;> rfl
    have hMem:concatAmbient Y (scalarPoint z)∈parameterizedScalarGraphOn V S g:=ha ▸ hz'
    rw [H,parameterizedScalarGraphOn_tuple_exact] at hMem
    exact hMem.2.2
  obtain ⟨p,hp,j,hRoot,hSimple⟩:=actual_graph_simple_atom A hD Y (g y t₀) hP hSingle
  let q:=cadGraphAtomDerivative p j
  have hq:q∈cadUniformLogAtoms A D:=Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hqD:=cadUniformLogAtoms_degree A hD q hq
  have hRow:∀t∈Ioo a c,t∉cadUniformLogRowCut A hS hD q hqD y:=fun t ht=>cadUniformLogCut_excludes_row A hS hD y q hq (hNo t ht)
  have hQuery:∀i:Fin 5,∀t∈Ioo a c,(cadUniformLogQuery A hS hD q hqD i).holds (concatAmbient y (scalarPoint t₀))↔
      (cadUniformLogQuery A hS hD q hqD i).holds (concatAmbient y (scalarPoint t)):=by
    intro i t ht
    apply cadUniformBooleanCut_constancy _ _ ordConnected_Ioo _ ht₀ ht
    intro u hu H
    apply hRow u hu
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,H⟩)
  have hTest:∀i:Fin 5,∀t∈Ioo a c,(cadUniformLogTest q i).holds (cadTuplePoint (n:=n) (k:=2) y ![t₀,g y t₀])↔
      (cadUniformLogTest q i).holds (cadTuplePoint (n:=n) (k:=2) y ![t,g y t]):=by
    intro i t ht
    have hQ0:=(cadGraphQuery_exact_open A (cadUniformLogTest q i) hS hD (cadUniformLogTest_bound q hqD i).1 (cadUniformLogTest_bound q hqD i).2 ha y hy t₀ (hSub ht₀))
    have hQt:=(cadGraphQuery_exact_open A (cadUniformLogTest q i) hS hD (cadUniformLogTest_bound q hqD i).1 (cadUniformLogTest_bound q hqD i).2 ha y hy t (hSub ht))
    exact hQ0.symm.trans ((hQuery i t ht).trans hQt)
  have hTuple:∀t:ℝ,concatAmbient (concatAmbient y (scalarPoint t)) (scalarPoint (g y t))=cadTuplePoint (n:=n) (k:=2) y ![t,g y t]:=by
    intro t;rw [cadTuplePoint_scalarGraph,concatAmbient_assoc_last];congr 2;ext i;fin_cases i <;> rfl
  have hQ0:(cadSimpleAtomTest q).holds (cadTuplePoint (n:=n) (k:=2) y ![t₀,g y t₀]):=by
    rw [←hTuple,cadSimpleAtomTest_exact]
    exact ⟨hRoot,hSimple⟩
  have hQ:∀t∈Ioo a c,(cadSimpleAtomTest q).holds (cadTuplePoint (n:=n) (k:=2) y ![t,g y t]):=fun t ht=>(hTest 0 t ht).mp hQ0
  have hRoot':∀t∈Ioo a c,saEval q (cadTuplePoint (n:=n) (k:=2) y ![t,g y t])=0:=by
    intro t ht
    have H:=hQ t ht
    rw [←hTuple,cadSimpleAtomTest_exact] at H
    rw [←hTuple]
    exact H.1
  have hSimple':∀t∈Ioo a c,saEval (cadGraphDZ q) (cadTuplePoint (n:=n) (k:=2) y ![t,g y t])≠0:=by
    intro t ht
    have H:=hQ t ht
    rw [←hTuple,cadSimpleAtomTest_exact] at H
    rw [cadGraphDZ_last_eval]
    exact H.2
  have hSign:∀p':MvPolynomial (Fin (n+2)) ℝ,∀i:Fin 5,cadUniformLogTest q i=.gtZero p'→
      CommonWeakSign (fun t=>saEval p' (cadTuplePoint (n:=n) (k:=2) y ![t,g y t])) (Ioo a c):=by
    intro p' i hi
    by_cases h:0<saEval p' (cadTuplePoint (n:=n) (k:=2) y ![t₀,g y t₀])
    · left
      intro t ht
      have H:=hTest i t ht
      rw [hi] at H
      exact ((H.mp h):0<saEval p' _).le
    · right
      intro t ht
      have H:=hTest i t ht
      rw [hi] at H
      exact le_of_not_gt (fun h'=>h (H.mpr h'))
  have hCoeff:∀t∈Ioo a c,t∉cadParameterizedCoefficientCut q (2*D) y:=by
    intro t ht ht'
    exact hRow t ht (Finset.mem_union_left _ ht')
  have H:=actual_prepared_parameterized_logder q hqD y (g y) hac hCont hRoot' hSimple' hNon
    (hSign _ 1 rfl) (hSign _ 2 rfl) (hSign _ 3 rfl) (hSign _ 4 rfl) hCoeff
  exact ⟨H.1,Or.inr ⟨hNon,by simpa [Nat.cast_mul] using H.2⟩⟩

end
end R604
