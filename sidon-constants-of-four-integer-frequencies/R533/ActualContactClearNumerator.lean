module
public import R533.ActualContactClearSyntaxDegree
public import R533.ActualAffineWeightedArithmetic
@[expose] public section
noncomputable section
namespace R533.Actual
open MvPolynomial ContactExpr
open scoped BigOperators

/-- The first summand contains only the m contact positions. All remaining
coordinates (including inverse phase coordinates, rescaled weights,
one inverse of the contact product, and T) have bounded degrees. -/
abbrev ClearedContactVar (R U I : Type*) :=
    I ⊕ (R ⊕ (U ⊕ (U ⊕ (I ⊕ Bool))))

def clearZVar {R U I:Type*} (i:I) : ClearedContactVar R U I := .inl i
def clearRealVar {R U I:Type*} (r:R) : ClearedContactVar R U I := .inr (.inl r)
def clearUnitVar {R U I:Type*} (u:U) : ClearedContactVar R U I := .inr (.inr (.inl u))
def clearUnitInvVar {R U I:Type*} (u:U) : ClearedContactVar R U I := .inr (.inr (.inr (.inl u)))
def clearLamVar {R U I:Type*} (i:I) : ClearedContactVar R U I := .inr (.inr (.inr (.inr (.inl i))))
def clearInvVar {R U I:Type*} : ClearedContactVar R U I := .inr (.inr (.inr (.inr (.inr false))))
def clearTVar {R U I:Type*} : ClearedContactVar R U I := .inr (.inr (.inr (.inr (.inr true))))

abbrev ClearedContactPoly (K R U I:Type*) [CommSemiring K] := MvPolynomial (ClearedContactVar R U I) K

/-- Weight 1 for each actual z_i and W for every other coordinate. -/
def clearedContactWeight {R U I:Type*} (W:ℕ) : ClearedContactVar R U I → ℕ
  | .inl _ => 1
  | .inr _ => W

variable {F K R U I:Type*} [Field F] [Field K]

/-- A genuinely denominator-cleared polynomial. Unlike replacing a negative
z-power by a power of the full product inverse, this multiplies only by the
necessary z-power. Negative noncontact unit coordinates have their own
bounded-degree slots. -/
def clearNumerator (η:F→+*K) (i:I) : ContactExpr F R (Option U) → ClearedContactPoly K R U I
  | .const c => C (η c)
  | .realVar r => X (clearRealVar r)
  | .unitVar none => X (clearZVar i)
  | .unitVar (some u) => X (clearUnitVar u)
  | .invVar none => 1
  | .invVar (some u) => X (clearUnitInvVar u)
  | .add p q =>
      X (clearZVar i) ^ (max (clearNeg p) (clearNeg q) - clearNeg p) * clearNumerator η i p +
      X (clearZVar i) ^ (max (clearNeg p) (clearNeg q) - clearNeg q) * clearNumerator η i q
  | .mul p q => clearNumerator η i p * clearNumerator η i q

def clearPaddedNumerator (η:F→+*K) (i:I) (N:ℕ) (E:ContactExpr F R (Option U)) :
    ClearedContactPoly K R U I :=
  X (clearZVar i) ^ (N-clearNeg E) * clearNumerator η i E

variable (a : ClearedContactVar R U I → K)

def clearedReal : R→K := fun r=>a (clearRealVar r)
def clearedUnit : U→K := fun u=>a (clearUnitVar u)
def clearedPosition : I→K := fun i=>a (clearZVar i)

theorem clearNumerator_eval (η:F→+*K) (i:I)
    (hzi : clearedPosition a i ≠ 0)
    (hu : ∀ u,a (clearUnitInvVar u) = (clearedUnit a u)⁻¹)
    (E:ContactExpr F R (Option U)) :
    MvPolynomial.eval a (clearNumerator η i E) =
      clearedPosition a i ^ clearNeg E *
        contactEval η E (clearedReal a) (clearedUnit a) (clearedPosition a i) := by
  induction E with
  | const c => simp [clearNumerator,clearNeg,syntaxDegree,contactEval,ContactExpr.eval]
  | realVar r => simp [clearNumerator,clearNeg,syntaxDegree,contactEval,ContactExpr.eval,clearedReal]
  | unitVar u =>
    cases u <;> simp [clearNumerator,clearNeg,syntaxDegree,contactEval,ContactExpr.eval,
      contactUnitValues,clearedPosition,clearedUnit]
  | invVar u =>
    cases u with
    | none =>
      simp [clearNumerator,clearNeg,syntaxDegree,contactEval,ContactExpr.eval,contactUnitValues,hzi]
    | some u =>
      simpa [clearNumerator,clearNeg,syntaxDegree,contactEval,ContactExpr.eval,contactUnitValues]
        using hu u
  | add p q hp hq =>
    simp only [clearNumerator,map_add,map_mul,map_pow,eval_X,hp,hq]
    change clearedPosition a i ^ (max (clearNeg p) (clearNeg q)-clearNeg p) *
      (clearedPosition a i ^ clearNeg p *
        contactEval η p (clearedReal a) (clearedUnit a) (clearedPosition a i)) +
      clearedPosition a i ^ (max (clearNeg p) (clearNeg q)-clearNeg q) *
      (clearedPosition a i ^ clearNeg q *
        contactEval η q (clearedReal a) (clearedUnit a) (clearedPosition a i)) = _
    rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,
      Nat.sub_add_cancel (le_max_left _ _), Nat.sub_add_cancel (le_max_right _ _)]
    change _ = clearedPosition a i ^ max (clearNeg p) (clearNeg q) *
      (contactEval η p (clearedReal a) (clearedUnit a) (clearedPosition a i) +
       contactEval η q (clearedReal a) (clearedUnit a) (clearedPosition a i))
    ring
  | mul p q hp hq =>
    simp only [clearNumerator,map_mul,hp,hq]
    change _ = clearedPosition a i ^ (clearNeg p+clearNeg q) *
      (contactEval η p (clearedReal a) (clearedUnit a) (clearedPosition a i) *
       contactEval η q (clearedReal a) (clearedUnit a) (clearedPosition a i))
    rw [pow_add]
    ring

theorem clearPaddedNumerator_eval (η:F→+*K) (i:I) (N:ℕ)
    (hzi : clearedPosition a i ≠ 0)
    (hu : ∀ u,a (clearUnitInvVar u) = (clearedUnit a u)⁻¹)
    (E:ContactExpr F R (Option U)) (hN:clearNeg E≤N) :
    MvPolynomial.eval a (clearPaddedNumerator η i N E) =
      clearedPosition a i ^ N * contactEval η E (clearedReal a)
        (clearedUnit a) (clearedPosition a i) := by
  rw [clearPaddedNumerator,map_mul,map_pow,eval_X,clearNumerator_eval a η i hzi hu E]
  change clearedPosition a i ^ (N-clearNeg E) *
    (clearedPosition a i ^ clearNeg E *
      contactEval η E (clearedReal a) (clearedUnit a) (clearedPosition a i)) = _
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hN]

end R533.Actual
