module
public import R604.ActualFiniteCutFormula

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem actual_finiteCut_formula (T:Finset ℝ)(E:ℝ→Prop)
    (h:∀t:ℝ,t∉T→∀ᶠu in 𝓝 t,E u↔E t):
    ∃b:SAExpr 1,b.size≤1+4*(T.card+1)^2∧b.degree≤1∧
      ∀x:ℝ,b.holds (scalarPoint x)↔E x:=by
  classical
  let L:Finset (Fin (T.card+1)×Bool):=
    Finset.univ.filter (fun l=>∃x:ℝ,E x∧cutLabel T x=l)
  have hL:∀l:L,∃x:ℝ,E x∧cutLabel T x=l.val:=
    fun l=>(Finset.mem_filter.mp l.property).2
  choose r hr hrl using hL
  let F:=L.attach.toList.map (fun l=>cutSignPattern T (r l))
  let b:=SAExpr.orList F
  have hBound:=SAExpr.orList_bound F (D:=1) (S:=1+2*T.card) (by
    intro a ha
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp ha
    exact cutSignPattern_bound T (r l))
  have hCard:L.card≤2*(T.card+1):=by
    have H:=L.card_le_univ
    simpa [Fintype.card_prod,Nat.mul_comm] using H
  have hLength:F.length=L.card:=by simp [F]
  refine ⟨b,hBound.1.trans ?_,hBound.2,?_⟩
  · rw [hLength]
    have H:=Nat.mul_le_mul_right (1+2*T.card+1) hCard
    calc
      _≤1+(2*(T.card+1))*(1+2*T.card+1):=Nat.add_le_add_left H _
      _=1+4*(T.card+1)^2:=by ring
  · intro x
    simp only [b,SAExpr.orList_exact,F,List.mem_map]
    constructor
    · rintro ⟨a,⟨l,hl,rfl⟩,ha⟩
      exact (actual_cutLabel_constancy h ((cutSignPattern_exact T (r l) x).mp ha)).mp (hr l)
    · intro hx
      have hMem:cutLabel T x∈L:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
      let l:L:=⟨cutLabel T x,hMem⟩
      exact ⟨cutSignPattern T (r l),⟨l,by simp,rfl⟩,
        (cutSignPattern_exact T (r l) x).mpr (hrl l)⟩

/-- Genuine quantitative elimination of one real variable retaining
one real parameter, with explicit polynomial bound on complete
Boolean syntax, not just number of roots or abstract cell count. -/
theorem actual_bivariate_quantitative_existential (a:SAExpr 2)(D:ℕ)
    (hSize:a.size≤D)(hDegree:a.degree≤D):
    ∃b:SAExpr 1,
      b.size≤1+4*(factorRootContinuationBudget (D^2+D) D+1)^2∧
      b.degree≤1∧∀t:ℝ,b.holds (scalarPoint t)↔
        ∃y:ℝ,a.holds (scalarGraphPoint t y):=by
  obtain ⟨T,hT,h⟩:=actual_bivariate_projection_local a D hSize hDegree
  obtain ⟨b,hS,hD,he⟩:=actual_finiteCut_formula T _ h
  refine ⟨b,hS.trans ?_,hD,he⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hT 1) 2)) _

end
end R604
