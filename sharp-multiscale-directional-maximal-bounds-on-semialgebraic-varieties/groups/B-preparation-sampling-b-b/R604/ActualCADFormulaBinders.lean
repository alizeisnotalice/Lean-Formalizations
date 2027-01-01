module
public import R604.ActualFiberDerivativeFormula

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadExistsFormula {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M):SAExpr n:=
  Classical.choose (actual_cad_quantitative_existential a hS hD)

theorem cadExistsFormula_bound {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M):
    (cadExistsFormula a hS hD).size≤cadQEBudget n M∧(cadExistsFormula a hS hD).degree≤cadQEBudget n M:=
  ⟨(Classical.choose_spec (actual_cad_quantitative_existential a hS hD)).1,
    (Classical.choose_spec (actual_cad_quantitative_existential a hS hD)).2.1⟩

theorem cadExistsFormula_exact {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M)(y:Ambient n):
    (cadExistsFormula a hS hD).holds y↔∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=
  (Classical.choose_spec (actual_cad_quantitative_existential a hS hD)).2.2 y

def cadForallFormula {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M):SAExpr n:=
  .neg (cadExistsFormula (.neg a) (M:=M+1) (by simp [SAExpr.size];omega) (by simpa [SAExpr.degree] using hD.trans (Nat.le_succ M)))

theorem cadForallFormula_bound {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M):
    (cadForallFormula a hS hD).size≤cadQEBudget n (M+1)+1∧
    (cadForallFormula a hS hD).degree≤cadQEBudget n (M+1)+1:=by
  unfold cadForallFormula
  have H:=cadExistsFormula_bound (.neg a) (M:=M+1) (by simp [SAExpr.size];omega) (by simpa [SAExpr.degree] using hD.trans (Nat.le_succ M))
  exact ⟨by simp [SAExpr.size];omega,by simp [SAExpr.degree];omega⟩

theorem cadForallFormula_exact {n M:ℕ}(a:SAExpr (n+1))(hS:a.size≤M)(hD:a.degree≤M)(y:Ambient n):
    (cadForallFormula a hS hD).holds y↔∀t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  unfold cadForallFormula
  rw [SAExpr.holds,cadExistsFormula_exact]
  simp [SAExpr.holds]

end
end R604
