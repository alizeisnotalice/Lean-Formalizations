module
public import R604.ActualWallFiberClosureFormula

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def wallFiberClosureBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly (m+1+n)).comp
    ((cadExistBlockBudgetPoly (m+1+n+1) (1+n)).comp (Polynomial.X+Polynomial.C (6+4*n))+4)+1

/-- Actual graph closure in each individual vertical fiber, not closure
in joint parameters. Its quantified coordinatewise approximation is
eliminated with a fixed-dimensional polynomial complexity bound. -/
theorem actual_wall_fiber_closure_qe {m n D:ℕ}(A:SAExpr ((m+1)+n))(hS:A.size≤D)(hD:A.degree≤D):
    ∃B:SAExpr ((m+1)+n),B.size≤(wallFiberClosureBudgetPoly m n).eval D∧
      B.degree≤(wallFiberClosureBudgetPoly m n).eval D∧
      ∀y:Ambient m,∀s:ℝ,∀v:Ambient n,
        B.holds (concatAmbient (concatAmbient y (scalarPoint s)) v)↔
          ∀ε:ℝ,0<ε→∃t:ℝ,∃w:Ambient n,A.holds (concatAmbient (concatAmbient y (scalarPoint t)) w)∧
            |t-s|<ε∧∀i:Fin n,|w i-v i|<ε:=by
  let M:=D+6+4*n
  obtain ⟨F,hFS,hFD,hF⟩:=actual_cad_quantitative_block_existential (wallCloseMatrix A)
    (wallCloseMatrix_bound A hS hD).1 (wallCloseMatrix_bound A hS hD).2
  let K:=cadExistBlockBudget (m+1+n+1) (1+n) M
  have hFE:∀y:Ambient m,∀s:ℝ,∀v:Ambient n,∀ε:ℝ,
      F.holds (concatAmbient (concatAmbient (concatAmbient y (scalarPoint s)) v) (scalarPoint ε))↔
        ∃t:ℝ,∃w:Ambient n,A.holds (concatAmbient (concatAmbient y (scalarPoint t)) w)∧
            |t-s|<ε∧∀i:Fin n,|w i-v i|<ε:=by
    intro y s v ε
    rw [hF]
    constructor
    · rintro ⟨z,hz⟩
      let t:=z (Fin.castAdd n (0:Fin 1))
      let w:Ambient n:=WithLp.toLp 2 (fun i=>z (Fin.natAdd 1 i))
      have H:concatAmbient (scalarPoint t) w=z:=by
        ext i
        induction i using Fin.addCases with
        | left i=>fin_cases i;rfl
        | right i=>simp [concatAmbient,w]
      rw [←H] at hz
      exact ⟨t,w,(wallCloseMatrix_exact A y s v ε t w).mp hz⟩
    · rintro ⟨t,w,hw⟩
      exact ⟨concatAmbient (scalarPoint t) w,(wallCloseMatrix_exact A y s v ε t w).mpr hw⟩
  let G:SAExpr ((m+1+n)+1):=.disj (.neg (.gtZero (MvPolynomial.X (Fin.last (m+1+n))))) F
  have hGS:G.size≤K+3:=by have H:F.size≤K:=hFS;simp [G,SAExpr.size];omega
  have hGD:G.degree≤K+3:=by have H:F.degree≤K:=hFD;simp [G,SAExpr.degree];omega
  let B:=cadForallFormula G hGS hGD
  have hB:=cadForallFormula_bound G hGS hGD
  have hBudget:(wallFiberClosureBudgetPoly m n).eval D=cadQEBudget (m+1+n) (K+4)+1:=by
    simp [wallFiberClosureBudgetPoly,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadExistBlockBudgetPoly_eval,K,M,Nat.add_assoc]
  rw [hBudget]
  refine ⟨B,hB.1,hB.2,?_⟩
  intro y s v
  unfold B
  rw [cadForallFormula_exact]
  apply forall_congr'
  intro ε
  have H:G.holds (concatAmbient (concatAmbient (concatAmbient y (scalarPoint s)) v) (scalarPoint ε))↔
      (0<ε→F.holds (concatAmbient (concatAmbient (concatAmbient y (scalarPoint s)) v) (scalarPoint ε))):=by
    change (¬0<saEval (MvPolynomial.X (Fin.last (m+1+n))) _∨_)↔_
    simp only [saEval,MvPolynomial.eval_X,concatAmbient_last]
    tauto
  rw [H,hFE]

end
end R604
