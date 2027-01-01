module
public import R604.PublicPaperVocabulary
public import R604.ActualCADQuantitativeQE
public import R604.ActualQualitativeBlockQE

@[expose] public section
namespace R604
open Polynomial Set
open scoped Classical
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadProjectionBudgetPoly

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadStackCountBudgetPoly
-- Source declaration relocated unchanged to PublicPaperVocabulary: cadStackSizeCostPoly

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadBudgetPoly

theorem cadProjectionBudgetPoly_eval (M:ℕ):
    cadProjectionBudgetPoly.eval M=cadProjectionBudget M:=by
  simp [cadProjectionBudgetPoly,cadProjectionBudget]

theorem cadStackCountBudgetPoly_eval (M:ℕ):
    cadStackCountBudgetPoly.eval M=cadStackCountBudget M:=by
  simp [cadStackCountBudgetPoly,cadStackCountBudget]

theorem cadStackSizeCostPoly_eval (M:ℕ):
    cadStackSizeCostPoly.eval M=cadStackSizeCost M:=by
  simp [cadStackSizeCostPoly,cadStackSizeCost]

theorem cadBudgetPoly_eval (n M:ℕ):(cadBudgetPoly n).eval M=cadBudget n M:=by
  induction n generalizing M with
  | zero=>simp [cadBudgetPoly,cadBudget]
  | succ n ih=>
    simp [cadBudgetPoly,cadBudget,Polynomial.eval_comp,cadProjectionBudgetPoly_eval,
      cadStackCountBudgetPoly_eval,cadStackSizeCostPoly_eval,ih]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadQEBudgetPoly

theorem cadQEBudgetPoly_eval (n M:ℕ):(cadQEBudgetPoly n).eval M=cadQEBudget n M:=by
  simp [cadQEBudgetPoly,cadQEBudget,Polynomial.eval_comp,cadProjectionBudgetPoly_eval,cadBudgetPoly_eval]

def cadExistBlockBudget (n:ℕ):ℕ→ℕ→ℕ
  | 0,M=>M
  | m+1,M=>cadExistBlockBudget n m (cadQEBudget (n+m) M)

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadExistBlockBudgetPoly

theorem cadExistBlockBudgetPoly_eval (n m M:ℕ):
    (cadExistBlockBudgetPoly n m).eval M=cadExistBlockBudget n m M:=by
  induction m generalizing M with
  | zero=>simp [cadExistBlockBudgetPoly,cadExistBlockBudget]
  | succ m ih=>simp [cadExistBlockBudgetPoly,cadExistBlockBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,ih]

/-- A fixed finite existential block has an explicit polynomial complexity
bound, with the same original arbitrary real coefficients and formulas. -/
theorem actual_cad_quantitative_block_existential {n m M:ℕ}(a:SAExpr (n+m))
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃b:SAExpr n,b.size≤cadExistBlockBudget n m M∧b.degree≤cadExistBlockBudget n m M∧
      ∀y:Ambient n,b.holds y↔∃z:Ambient m,a.holds (concatAmbient y z):=by
  induction m generalizing M with
  | zero=>
    refine ⟨a,hS,hD,?_⟩
    intro y
    simp only [concatAmbient_zero_right]
    exact ⟨fun h=>⟨0,h⟩,fun ⟨_,h⟩=>h⟩
  | succ m ih=>
    obtain ⟨a',hS',hD',hA'⟩:=actual_cad_quantitative_existential (n:=n+m) a hS hD
    obtain ⟨b,hB,hD,hb⟩:=ih a' hS' hD'
    refine ⟨b,hB,hD,?_⟩
    intro y
    rw [hb]
    simp_rw [hA']
    constructor
    · rintro ⟨z,t,h⟩
      exact ⟨concatAmbient z (scalarPoint t),by simpa [concatAmbient_assoc_last] using h⟩
    · rintro ⟨z,h⟩
      refine ⟨parameterBase z,z (Fin.last m),?_⟩
      rw [concatAmbient_assoc_last,parameterBase_last_concat]
      exact h

theorem actual_cad_quantitative_block_universal {n m M:ℕ}(a:SAExpr (n+m))
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃b:SAExpr n,b.size≤cadExistBlockBudget n m (M+1)+1∧
      b.degree≤cadExistBlockBudget n m (M+1)+1∧
      ∀y:Ambient n,b.holds y↔∀z:Ambient m,a.holds (concatAmbient y z):=by
  obtain ⟨b,hB,hD,hb⟩:=actual_cad_quantitative_block_existential (n:=n) (m:=m)
    (M:=M+1) (.neg a) (by simp [SAExpr.size];omega)
    (hD.trans (Nat.le_succ M))
  refine ⟨.neg b,by simp [SAExpr.size];omega,by simp [SAExpr.degree];omega,?_⟩
  intro y
  simp only [SAExpr.holds,hb,not_exists,not_not]

end
end R604
