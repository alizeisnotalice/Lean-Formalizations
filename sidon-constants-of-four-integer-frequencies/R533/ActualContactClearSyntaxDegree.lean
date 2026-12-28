module
public import R533.ActualContactDifferentialIdentity
@[expose] public section
noncomputable section
namespace R533.Actual
namespace ContactExpr

variable {F R U : Type*} [Field F]

/-- Literal monomial degree bound on a finite Laurent syntax: additions take
the maximum, multiplications add, and the three atom classes have chosen
nonnegative degrees. -/
def syntaxDegree (r:R→ℕ) (u v:U→ℕ) : ContactExpr F R U → ℕ
  | .const _ => 0
  | .realVar i => r i
  | .unitVar i => u i
  | .invVar i => v i
  | .add p q => max (syntaxDegree r u v p) (syntaxDegree r u v q)
  | .mul p q => syntaxDegree r u v p + syntaxDegree r u v q

theorem syntaxDegree_partialR [DecidableEq R] (r:R→ℕ) (u v:U→ℕ)
    (j:R) (E:ContactExpr F R U) :
    syntaxDegree r u v (E.partialR j) ≤ syntaxDegree r u v E := by
  induction E with
  | const c => simp [partialR,syntaxDegree]
  | realVar i => simp [partialR,syntaxDegree]
  | unitVar i => simp [partialR,syntaxDegree]
  | invVar i => simp [partialR,syntaxDegree]
  | add p q hp hq =>
    simp only [partialR,syntaxDegree]
    exact max_le_max hp hq
  | mul p q hp hq =>
    simp only [partialR,syntaxDegree]
    exact max_le (add_le_add hp le_rfl) (add_le_add le_rfl hq)

theorem syntaxDegree_eulerU [DecidableEq U] (r:R→ℕ) (u v:U→ℕ)
    (j:U) (E:ContactExpr F R U) :
    syntaxDegree r u v (E.eulerU j) ≤ syntaxDegree r u v E := by
  induction E with
  | const c => simp [eulerU,syntaxDegree]
  | realVar i => simp [eulerU,syntaxDegree]
  | unitVar i => by_cases h:j=i <;> simp [eulerU,h,syntaxDegree]
  | invVar i => by_cases h:j=i <;> simp [eulerU,h,syntaxDegree]
  | add p q hp hq =>
    simp only [eulerU,syntaxDegree]
    exact max_le_max hp hq
  | mul p q hp hq =>
    simp only [eulerU,syntaxDegree]
    exact max_le (add_le_add hp le_rfl) (add_le_add le_rfl hq)

/-- Positive and negative z powers, and a uniform bound for the total degree
in all other parameters. These are deliberately not the degree of the
old common-product inverse encoding, in which negative powers inflate
all other coordinates. -/
def clearNeg (E:ContactExpr F R (Option U)) : ℕ :=
  syntaxDegree (fun _ => 0) (fun _=>0) (fun i=>i.elim 1 (fun _=>0)) E

def clearPos (E:ContactExpr F R (Option U)) : ℕ :=
  syntaxDegree (fun _ => 0) (fun i=>i.elim 1 (fun _=>0)) (fun _=>0) E

def clearBase (E:ContactExpr F R (Option U)) : ℕ :=
  syntaxDegree (fun _ => 1) (fun i=>i.elim 0 (fun _=>1))
    (fun i=>i.elim 0 (fun _=>1)) E

theorem clearNeg_partial [DecidableEq R] (j:R) (E:ContactExpr F R (Option U)) :
    clearNeg (E.partialR j) ≤ clearNeg E :=
  syntaxDegree_partialR _ _ _ _ _

theorem clearPos_partial [DecidableEq R] (j:R) (E:ContactExpr F R (Option U)) :
    clearPos (E.partialR j) ≤ clearPos E :=
  syntaxDegree_partialR _ _ _ _ _

theorem clearBase_partial [DecidableEq R] (j:R) (E:ContactExpr F R (Option U)) :
    clearBase (E.partialR j) ≤ clearBase E :=
  syntaxDegree_partialR _ _ _ _ _

theorem clearNeg_euler [DecidableEq U] (j:Option U) (E:ContactExpr F R (Option U)) :
    clearNeg (E.eulerU j) ≤ clearNeg E :=
  syntaxDegree_eulerU _ _ _ _ _

theorem clearPos_euler [DecidableEq U] (j:Option U) (E:ContactExpr F R (Option U)) :
    clearPos (E.eulerU j) ≤ clearPos E :=
  syntaxDegree_eulerU _ _ _ _ _

theorem clearBase_euler [DecidableEq U] (j:Option U) (E:ContactExpr F R (Option U)) :
    clearBase (E.eulerU j) ≤ clearBase E :=
  syntaxDegree_eulerU _ _ _ _ _

end ContactExpr
end R533.Actual
