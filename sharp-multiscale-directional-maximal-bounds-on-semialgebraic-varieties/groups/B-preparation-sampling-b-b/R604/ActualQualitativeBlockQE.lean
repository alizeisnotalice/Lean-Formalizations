module
public import R604.ActualQualitativeParameterQE

@[expose] public section
namespace R604
open Set
noncomputable section

theorem concatAmbient_assoc_last {n m:ℕ}(x:Ambient n)(y:Ambient m)(t:ℝ):
    concatAmbient (concatAmbient x y) (scalarPoint t)=concatAmbient x (concatAmbient y (scalarPoint t)):=by
  ext i
  change Fin.append (Fin.append (fun j=>x j) (fun j=>y j)) (fun (_:Fin 1)=>t) i=
    Fin.append (fun j=>x j) (Fin.append (fun j=>y j) (fun (_:Fin 1)=>t)) i
  rw [Fin.append_assoc]
  rfl

theorem concatAmbient_zero_right {n:ℕ}(x:Ambient n)(z:Ambient 0):
    concatAmbient x z=x:=by
  ext i
  change Fin.append (fun j=>x j) (fun j=>z j) i=x i
  have H:i=Fin.castAdd 0 i:=rfl
  rw [H,Fin.append_left]
  rfl

def eliminateBlockExistential (n:ℕ): (m:ℕ)→SAExpr (n+m)→SAExpr n
  | 0,a=>a
  | m+1,a=>eliminateBlockExistential n m (eliminateLastExistential a)

/-- Qualitative quantifier elimination for any number of real variables,
with arbitrary retained parameters. Every quantifier is removed,
using the actual polynomial syntax of the source formula. -/
theorem actual_eliminate_block_existential {n m:ℕ}(a:SAExpr (n+m))(x:Ambient n):
    (eliminateBlockExistential n m a).holds x↔∃z:Ambient m,a.holds (concatAmbient x z):=by
  induction m with
  | zero=>
    simp only [eliminateBlockExistential,concatAmbient_zero_right]
    exact ⟨fun h=>⟨0,h⟩,fun ⟨_,h⟩=>h⟩
  | succ m ih=>
    rw [eliminateBlockExistential,ih]
    simp_rw [actual_eliminate_last_existential]
    constructor
    · rintro ⟨z,t,h⟩
      exact ⟨concatAmbient z (scalarPoint t),by simpa [concatAmbient_assoc_last] using h⟩
    · rintro ⟨z,h⟩
      refine ⟨parameterBase z,z (Fin.last m),?_⟩
      rw [concatAmbient_assoc_last,parameterBase_last_concat]
      exact h

theorem actual_eliminate_block_universal {n m:ℕ}(a:SAExpr (n+m))(x:Ambient n):
    (SAExpr.neg (eliminateBlockExistential n m (.neg a))).holds x↔
      ∀z:Ambient m,a.holds (concatAmbient x z):=by
  simp [SAExpr.holds,actual_eliminate_block_existential]

theorem actual_semialgebraic_projected_set_qualitative {n m:ℕ}(a:SAExpr (n+m)):
    ∃D:ℕ,SemialgebraicComplexity D
      {x:Ambient n|∃z:Ambient m,a.holds (concatAmbient x z)}:=by
  let b:=eliminateBlockExistential n m a
  refine ⟨max b.size b.degree,b,le_max_left _ _,le_max_right _ _,?_⟩
  ext x
  exact actual_eliminate_block_existential a x

end
end R604
