module
public import R587.ActualCircleFactorSeries
@[expose] public section
noncomputable section
namespace R587
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
open scoped CStarAlgebra ComplexOrder

abbrev CircleTuple : ℕ→Type
  | 0=>PUnit
  | n+1=>CircleExponentIndex×CircleTuple n

instance circleTupleCountable (n:ℕ):Countable (CircleTuple n):=by
  induction n with
  | zero=>change Countable PUnit;infer_instance
  | succ n ih=>change Countable (CircleExponentIndex×CircleTuple n);infer_instance

def circleTupleWords : (n:ℕ)→CircleTuple n→List ℤ
  | 0,_=>[]
  | n+1,x=>circleSignedExponent x.1::circleTupleWords n x.2

theorem circleTupleWords_length (n:ℕ)(x:CircleTuple n):(circleTupleWords n x).length=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [circleTupleWords,ih]

theorem circleTupleWords_injective (n:ℕ):Function.Injective (circleTupleWords n):=by
  induction n with
  | zero=>intro a b h;change (a:PUnit)=b;exact Subsingleton.elim a b
  | succ n ih=>
    intro a b h
    change circleSignedExponent a.1::circleTupleWords n a.2=circleSignedExponent b.1::circleTupleWords n b.2 at h
    have H:=List.cons.inj h
    exact Prod.ext (circleSignedExponent_injective H.1) (ih H.2)

def circleTupleDegree : (n:ℕ)→CircleTuple n→ℕ
  | 0,_=>0
  | n+1,x=>circleSignedDegree x.1+circleTupleDegree n x.2

theorem circleTupleDegree_length (n:ℕ)(x:CircleTuple n):
    circleTupleDegree n x=((circleTupleWords n x).map Int.natAbs).sum:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [circleTupleDegree,circleTupleWords,List.map_cons,List.sum_cons,circleSignedDegree,ih]

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def circleTupleTerm (u:ℕ→unitary A)(δ:ℝ)(α:ℕ→ℝ):
    (a n:ℕ)→CircleTuple n→C(Circle,A)
  | _,0,_=>1
  | a,n+1,x=>circleFactorTimeTerm (u a) δ (α a) x.1*circleTupleTerm u δ α (a+1) n x.2

def circleTupleProduct (u:ℕ→unitary A)(δ:ℝ)(α:ℕ→ℝ):ℕ→ℕ→C(Circle,A)
  | _,0=>1
  | a,n+1=>circleFactorTime (u a) δ (α a)*circleTupleProduct u δ α (a+1) n

theorem circleTupleTerm_abs (u:ℕ→unitary A)(δ:ℝ)(α:ℕ→ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∀n a:ℕ,Summable (fun x:CircleTuple n=>‖circleTupleTerm u δ α a n x‖):=by
  intro n
  induction n with
  | zero=>intro a;change Summable (fun _ :PUnit=>‖(1:C(Circle,A))‖);exact (hasSum_fintype _).summable
  | succ n ih=>
    intro a
    change Summable (fun x:CircleExponentIndex×CircleTuple n=>‖circleFactorTimeTerm (u a) δ (α a) x.1*circleTupleTerm u δ α (a+1) n x.2‖)
    have h₁:=circleFactorTimeTerm_abs (u a) δ (α a) hδ hδ1
    have h₂:=ih (a+1)
    have H:Summable (fun x:CircleExponentIndex×CircleTuple n=>‖circleFactorTimeTerm (u a) δ (α a) x.1‖*‖circleTupleTerm u δ α (a+1) n x.2‖):=
      summable_mul_of_summable_norm (f:=fun j=>‖circleFactorTimeTerm (u a) δ (α a) j‖) (g:=fun x=>‖circleTupleTerm u δ α (a+1) n x‖) (by simpa only [norm_norm] using h₁) (by simpa only [norm_norm] using h₂)
    exact H.of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_mul_le _ _)

theorem circleTupleTerm_hasSum (u:ℕ→unitary A)(δ:ℝ)(α:ℕ→ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∀n a:ℕ,HasSum (circleTupleTerm u δ α a n) (circleTupleProduct u δ α a n):=by
  intro n
  induction n with
  | zero=>intro a;change HasSum (fun _ :PUnit=>(1:C(Circle,A))) 1;simpa using hasSum_fintype (fun _ :PUnit=>(1:C(Circle,A)))
  | succ n ih=>
    intro a
    change HasSum (fun x:CircleExponentIndex×CircleTuple n=>circleFactorTimeTerm (u a) δ (α a) x.1*circleTupleTerm u δ α (a+1) n x.2)
      (circleFactorTime (u a) δ (α a)*circleTupleProduct u δ α (a+1) n)
    exact (circleFactorTime_hasSum (u a) δ (α a) hδ hδ1).mul (ih (a+1))
      ((circleTupleTerm_abs u δ α hδ hδ1 (n+1) a).of_norm)

def circleTupleCoefficient (δ:ℝ)(α:ℕ→ℝ): (a n:ℕ)→CircleTuple n→ℂ
  | _,0,_=>1
  | a,n+1,x=>circleSignedCoeff δ (α a) x.1*circleTupleCoefficient δ α (a+1) n x.2

def circleTupleUnitary (u:ℕ→unitary A): (a n:ℕ)→CircleTuple n→unitary A
  | _,0,_=>1
  | a,n+1,x=>u a^circleSignedExponent x.1*circleTupleUnitary u (a+1) n x.2

theorem circleTupleTerm_formula (u:ℕ→unitary A)(δ:ℝ)(α:ℕ→ℝ)(z:Circle):
    ∀n a:ℕ,∀x:CircleTuple n,
      circleTupleTerm u δ α a n x z=(circleTupleCoefficient δ α a n x*circleMode (circleTupleDegree n x:ℤ) z)•
        (circleTupleUnitary u a n x:A):=by
  intro n
  induction n with
  | zero=>intro a x;simp [circleTupleTerm,circleTupleCoefficient,circleTupleDegree,circleTupleUnitary,circleMode_zero]
  | succ n ih=>
    intro a x
    change circleFactorTimeTerm (u a) δ (α a) x.1 z*circleTupleTerm u δ α (a+1) n x.2 z=_
    rw [ih]
    simp only [circleTupleCoefficient,circleTupleDegree,circleTupleUnitary,Nat.cast_add,circleMode_add,
      ContinuousMap.mul_apply]
    change (((circleSignedCoeff δ (α a) x.1)*circleMode (circleSignedDegree x.1:ℤ) z)•((u a^circleSignedExponent x.1:unitary A):A))*_=_
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    ring

end R587
