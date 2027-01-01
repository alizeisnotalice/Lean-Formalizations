module
public import R604.ActualDerivativeSignQueries

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadDerivativeSignCut {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n):Finset ℝ:=
  cadUniformBooleanCut (cadDerivativeSignQuery A hS hD true) y∪cadUniformBooleanCut (cadDerivativeSignQuery A hS hD false) y

def cadDerivativeSignCutFormula {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D):SAExpr (n+1):=
  .disj (cadUniformBooleanCutFormula (cadDerivativeSignQuery A hS hD true) (cadDerivativeSignQuery_bound A hS hD true).2)
    (cadUniformBooleanCutFormula (cadDerivativeSignQuery A hS hD false) (cadDerivativeSignQuery_bound A hS hD false).2)

def cadDerivativeSignCutCard (n D:ℕ):ℕ:=2*(cadDerivativeSignQueryBudget n D)^2

def cadDerivativeSignCutComplexity (n D:ℕ):ℕ:=2*cadUniformBooleanCutBudget n (cadDerivativeSignQueryBudget n D)+1

theorem cadDerivativeSignCut_card {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n):
    (cadDerivativeSignCut A hS hD y).card≤cadDerivativeSignCutCard n D:=by
  unfold cadDerivativeSignCut cadDerivativeSignCutCard
  have H1:=cadUniformBooleanCut_card _ (cadDerivativeSignQuery_bound A hS hD true).1 (cadDerivativeSignQuery_bound A hS hD true).2 y
  have H2:=cadUniformBooleanCut_card _ (cadDerivativeSignQuery_bound A hS hD false).1 (cadDerivativeSignQuery_bound A hS hD false).2 y
  exact (Finset.card_union_le _ _).trans (by omega)

theorem cadDerivativeSignCutFormula_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D):
    (cadDerivativeSignCutFormula A hS hD).size≤cadDerivativeSignCutComplexity n D∧(cadDerivativeSignCutFormula A hS hD).degree≤cadDerivativeSignCutComplexity n D:=by
  have H1:=cadUniformBooleanCutFormula_bound _ (cadDerivativeSignQuery_bound A hS hD true).1 (cadDerivativeSignQuery_bound A hS hD true).2
  have H2:=cadUniformBooleanCutFormula_bound _ (cadDerivativeSignQuery_bound A hS hD false).1 (cadDerivativeSignQuery_bound A hS hD false).2
  unfold cadDerivativeSignCutFormula cadDerivativeSignCutComplexity
  simp only [SAExpr.size,SAExpr.degree,max_le_iff]
  exact ⟨by omega,by omega,by omega⟩

theorem cadDerivativeSignCutFormula_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(y:Ambient n)(t:ℝ):
    (cadDerivativeSignCutFormula A hS hD).holds (concatAmbient y (scalarPoint t))↔t∈cadDerivativeSignCut A hS hD y:=by
  unfold cadDerivativeSignCutFormula cadDerivativeSignCut
  simp only [SAExpr.holds,cadUniformBooleanCutFormula_exact,Finset.mem_union]

theorem actual_uniform_derivative_partition {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V){a c:ℝ}(hac:a<c)(hSub:Ioo a c⊆S y)
    (hg:∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)(hNo:∀t∈Ioo a c,t∉cadDerivativeSignCut A hS hD y):
    (∀t∈Ioo a c,g y t=g y ((a+c)/2))∨
      ((∀t∈Ioo a c,deriv (g y) t≠0)∧(StrictMonoOn (g y) (Ioo a c)∨StrictAntiOn (g y) (Ioo a c))):=by
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  have hNhd:∀t∈Ioo a c,S y∈𝓝 t:=fun t ht=>Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hSub
  have hE:∀b:Bool,∀t∈Ioo a c,(if b then 0<deriv (g y) t₀ else deriv (g y) t₀<0)↔(if b then 0<deriv (g y) t else deriv (g y) t<0):=by
    intro b t ht
    have hNo':∀u∈Ioo a c,u∉cadUniformBooleanCut (cadDerivativeSignQuery A hS hD b) y:=by
      intro u hu hU
      apply hNo u hu
      unfold cadDerivativeSignCut
      cases b
      · exact Finset.mem_union_right _ hU
      · exact Finset.mem_union_left _ hU
    exact (cadDerivativeSignQuery_exact A hS hD b ha y hy t₀ (hNhd t₀ ht₀) (hg t₀ ht₀)).symm.trans
      ((cadUniformBooleanCut_constancy _ _ ordConnected_Ioo hNo' ht₀ ht).trans
      (cadDerivativeSignQuery_exact A hS hD b ha y hy t (hNhd t ht) (hg t ht)))
  have hC:ContinuousOn (g y) (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  rcases lt_trichotomy (deriv (g y) t₀) 0 with hNeg|hZero|hPos
  · have H:∀t∈Ioo a c,deriv (g y) t<0:=fun t ht=>(hE false t ht).mp hNeg
    exact Or.inr ⟨fun t ht=>(H t ht).ne,Or.inr (strictAntiOn_of_deriv_neg (convex_Ioo a c) hC (fun t ht=>H t (interior_subset ht)))⟩
  · have H:∀t∈Ioo a c,deriv (g y) t=0:=by
      intro t ht
      have hP:¬0<deriv (g y) t:=fun H=>(show ¬0<deriv (g y) t₀ by rw [hZero];norm_num) ((hE true t ht).mpr H)
      have hN:¬deriv (g y) t<0:=fun H=>(show ¬deriv (g y) t₀<0 by rw [hZero];norm_num) ((hE false t ht).mpr H)
      linarith
    have hD:DifferentiableOn ℝ (g y) (interior (Ioo a c)):=fun t ht=>(hg t (interior_subset ht)).differentiableWithinAt
    have hM:=monotoneOn_of_deriv_nonneg (convex_Ioo a c) hC hD (fun t ht=>by rw [H t (interior_subset ht)])
    have hA:=antitoneOn_of_deriv_nonpos (convex_Ioo a c) hC hD (fun t ht=>by rw [H t (interior_subset ht)])
    left
    intro t ht
    rcases le_total t t₀ with h|h
    · exact le_antisymm (hM ht ht₀ h) (hA ht ht₀ h)
    · exact le_antisymm (hA ht₀ ht h) (hM ht₀ ht h)
  · have H:∀t∈Ioo a c,0<deriv (g y) t:=fun t ht=>(hE true t ht).mp hPos
    exact Or.inr ⟨fun t ht=>(H t ht).ne',Or.inl (strictMonoOn_of_deriv_pos (convex_Ioo a c) hC (fun t ht=>H t (interior_subset ht)))⟩

end
end R604
