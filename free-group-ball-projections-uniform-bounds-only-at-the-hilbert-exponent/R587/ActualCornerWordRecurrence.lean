module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualFreeVarianceUniform
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A]

/- Actual gap factor Q between equal signs, Q−t1 between inverse signs. -/
-- Exact definition is in OriginalScopeWordVocabulary.

-- Exact definition is in OriginalScopeWordVocabulary.

-- Exact definition is in OriginalScopeWordVocabulary.

/-- Sum of all sign sequences of prescribed length, with the modified gaps. -/
def cornerTailSum (Q:A)(U:Bool→A)(t:ℝ):ℕ→Bool→A
  | 0,_=>Q
  | m+1,p=>cornerGap Q t p false*U false*cornerTailSum Q U t m false+
      cornerGap Q t p true*U true*cornerTailSum Q U t m true

def cornerSignSum (Q:A)(U:Bool→A)(t:ℝ):ℕ→A
  | 0=>Q
  | m+1=>Q*U false*cornerTailSum Q U t m false+
          Q*U true*cornerTailSum Q U t m true

-- Exact definition is in OriginalScopeWordVocabulary.

theorem allCornerSigns_length (m:ℕ):(allCornerSigns m).length=2^m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [allCornerSigns,ih,pow_succ];ring

theorem allCornerSigns_mem (m:ℕ)(w:List Bool):w∈allCornerSigns m↔w.length=m:=by
  induction m generalizing w with
  | zero=>simp [allCornerSigns]
  | succ m ih=>
    cases w with
    | nil=>simp [allCornerSigns]
    | cons p w=>cases p <;> simp [allCornerSigns,ih]

theorem corner_list_mul_sum {X:Type*}(a:A)(f:X→A)(L:List X):
    a*(L.map f).sum=(L.map (fun x=>a*f x)).sum:=by
  induction L with
  | nil=>simp
  | cons x L ih=>simp [mul_add,ih]

theorem cornerTailSum_wordSum (Q:A)(U:Bool→A)(t:ℝ)(m:ℕ)(p:Bool):
    cornerTailSum Q U t m p=((allCornerSigns m).map (cornerWordTail Q U t p)).sum:=by
  induction m generalizing p with
  | zero=>simp [cornerTailSum,allCornerSigns,cornerWordTail]
  | succ m ih=>
    simp [cornerTailSum,allCornerSigns,List.map_map,Function.comp_def,cornerWordTail,ih,
      corner_list_mul_sum]

theorem cornerSignSum_wordSum (Q:A)(U:Bool→A)(t:ℝ)(m:ℕ):
    cornerSignSum Q U t m=((allCornerSigns m).map (cornerWord Q U t)).sum:=by
  cases m with
  | zero=>simp [cornerSignSum,allCornerSigns,cornerWord]
  | succ m=>simp [cornerSignSum,allCornerSigns,List.map_map,Function.comp_def,cornerWord,
      cornerTailSum_wordSum,corner_list_mul_sum]

theorem cornerSignSum_left_unit (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)(m:ℕ):
    Q*cornerSignSum Q U t m=cornerSignSum Q U t m:=by
  cases m with
  | zero=>exact hQ
  | succ m=>simp only [cornerSignSum,mul_add,←mul_assoc,hQ]

theorem cornerTailSum_right_unit (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)(m:ℕ)(p:Bool):
    cornerTailSum Q U t m p*Q=cornerTailSum Q U t m p:=by
  induction m generalizing p with
  | zero=>exact hQ
  | succ m ih=>simp only [cornerTailSum,add_mul,mul_assoc,ih]

theorem cornerSignSum_right_unit (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)(m:ℕ):
    cornerSignSum Q U t m*Q=cornerSignSum Q U t m:=by
  cases m with
  | zero=>exact hQ
  | succ m=>simp only [cornerSignSum,add_mul,mul_assoc,cornerTailSum_right_unit Q U t hQ]

theorem cornerSignSum_recurrence_raw (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)
    (hU₁:U false*U true=1)(hU₂:U true*U false=1)(m:ℕ):
    cornerSignSum Q U t 1*cornerSignSum Q U t (m+1)=cornerSignSum Q U t (m+2)+
      t•(Q*(cornerTailSum Q U t m false+cornerTailSum Q U t m true)):=by
  let a:=U false
  let b:=U true
  let F:=cornerTailSum Q U t m false
  let T:=cornerTailSum Q U t m true
  change (Q*a*Q+Q*b*Q)*(Q*a*F+Q*b*T)=
    Q*a*(Q*a*F+(Q-t•1)*b*T)+Q*b*((Q-t•1)*a*F+Q*b*T)+t•(Q*(F+T))
  have hf:Q*a*b*T=Q*T:=by rw [mul_assoc Q a b,hU₁,mul_one]
  have ht:Q*b*a*F=Q*F:=by rw [mul_assoc Q b a,hU₂,mul_one]
  simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add]
  -- Put every monomial into the same left-associated form.
  have hQQ (x:A):x*Q*Q=x*Q:=by rw [mul_assoc,hQ]
  simp only [←mul_assoc,hQQ,hf,ht,mul_one]
  module

theorem cornerTailSum_pair_left (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)(m:ℕ):
    Q*(cornerTailSum Q U t (m+1) false+cornerTailSum Q U t (m+1) true)=
      (2-t)•cornerSignSum Q U t (m+1):=by
  simp only [cornerTailSum,cornerGap,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
    cornerSignSum,mul_add,smul_add,←mul_assoc,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hQ,sub_smul,two_smul]
  module

theorem cornerSignSum_recurrence_one (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)
    (hU₁:U false*U true=1)(hU₂:U true*U false=1):
    cornerSignSum Q U t 1*cornerSignSum Q U t 1=cornerSignSum Q U t 2+(2*t)•Q:=by
  rw [cornerSignSum_recurrence_raw Q U t hQ hU₁ hU₂ 0]
  simp only [cornerTailSum,mul_add,hQ,smul_add,two_mul,add_smul]

theorem cornerSignSum_recurrence_succ (Q:A)(U:Bool→A)(t:ℝ)(hQ:Q*Q=Q)
    (hU₁:U false*U true=1)(hU₂:U true*U false=1)(m:ℕ):
    cornerSignSum Q U t 1*cornerSignSum Q U t (m+2)=cornerSignSum Q U t (m+3)+
      (t*(2-t))•cornerSignSum Q U t (m+1):=by
  rw [cornerSignSum_recurrence_raw Q U t hQ hU₁ hU₂ (m+1),cornerTailSum_pair_left Q U t hQ m,smul_smul]

end R587
