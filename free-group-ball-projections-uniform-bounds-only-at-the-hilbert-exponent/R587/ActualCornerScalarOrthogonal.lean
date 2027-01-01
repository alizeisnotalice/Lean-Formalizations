module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerScalarRecurrence
@[expose] public section
noncomputable section
namespace R587
open Polynomial MeasureTheory

-- R587.cornerScalarInner is defined in the literal public mathematical vocabulary.

theorem cornerScalarInner_zero {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ):
    cornerScalarInner σ 0 n=if n=0 then 1 else 0:=by
  unfold cornerScalarInner
  simp only [cornerScalarPoly,eval_one,one_mul]
  exact cornerAngleMeasure_P_mean hσ hσ1 n

theorem cornerScalarInner_symm (σ:ℝ)(m n:ℕ):cornerScalarInner σ m n=cornerScalarInner σ n m:=by
  unfold cornerScalarInner
  congr 1
  funext θ
  ring

theorem cornerScalarInner_balance {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(m n:ℕ):
    cornerJacobi σ m*cornerScalarInner σ (m+1) n+
      (if m=0 then 0 else cornerJacobi σ (m-1)*cornerScalarInner σ (m-1) n)=
    cornerJacobi σ n*cornerScalarInner σ m (n+1)+
      (if n=0 then 0 else cornerJacobi σ (n-1)*cornerScalarInner σ m (n-1)):=by
  let I:=fun P:Polynomial ℝ=>∫θ,P.eval (Real.cos θ) ∂cornerAngleMeasure σ
  have hMul (P Q:Polynomial ℝ):I (P*Q)=∫θ,P.eval (Real.cos θ)*Q.eval (Real.cos θ) ∂cornerAngleMeasure σ:=by
    unfold I;simp only [eval_mul]
  have hAdd (P Q:Polynomial ℝ):I (P+Q)=I P+I Q:=by
    unfold I
    simp only [eval_add]
    exact integral_add (cornerAngleMeasure_poly_integrable hσ hσ1 _) (cornerAngleMeasure_poly_integrable hσ hσ1 _)
  have hC (a:ℝ)(P:Polynomial ℝ):I (C a*P)=a*I P:=by
    unfold I;simp only [eval_mul,eval_C,integral_const_mul]
  have hZero:I 0=0:=by simp [I]
  have hDef (a b:ℕ):I (cornerScalarPoly σ a*cornerScalarPoly σ b)=cornerScalarInner σ a b:=hMul _ _
  have hRec (a b:ℕ):I (2*X*cornerScalarPoly σ a*cornerScalarPoly σ b)=
      cornerJacobi σ a*cornerScalarInner σ (a+1) b+
        (if a=0 then 0 else cornerJacobi σ (a-1)*cornerScalarInner σ (a-1) b):=by
    rw [cornerScalarPoly_recurrence hσ,add_mul,hAdd,mul_assoc,hC,hDef]
    split_ifs with ha
    · rw [zero_mul,hZero]
    · rw [mul_assoc,hC,hDef]
  have hM:=hRec m n
  have hN:=hRec n m
  calc
    _=I (2*X*cornerScalarPoly σ m*cornerScalarPoly σ n):=hM.symm
    _=I (2*X*cornerScalarPoly σ n*cornerScalarPoly σ m):=by congr 1;ring
    _=_:=hN
    _=_:=by rw [cornerScalarInner_symm σ (n+1) m];split_ifs <;> simp only [cornerScalarInner_symm σ (n-1) m]

theorem cornerScalarInner_orthonormal {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(m n:ℕ):
    cornerScalarInner σ m n=if m=n then 1 else 0:=by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih=>
    cases m with
    | zero=>simpa [eq_comm] using cornerScalarInner_zero hσ hσ1 n
    | succ m=>
      have IH:∀j,cornerScalarInner σ m j=if m=j then 1 else 0:=fun j=>ih m (by omega) j
      have H:=cornerScalarInner_balance hσ hσ1 m n
      rw [IH,IH] at H
      have hL:(if m=0 then 0 else cornerJacobi σ (m-1)*cornerScalarInner σ (m-1) n)=
          (if m=0 then 0 else cornerJacobi σ (m-1)*(if m-1=n then 1 else 0)):=by
        by_cases hm:m=0
        · rw [if_pos hm,if_pos hm]
        · rw [if_neg hm,if_neg hm,ih (m-1) (by omega) n]
      rw [hL] at H
      have hb:=cornerJacobi_pos hσ m
      by_cases hn:n=m+1
      · subst n
        simp only [if_pos rfl,show m≠m+1+1 by omega,if_false,mul_zero,
          show m+1≠0 by omega,show m+1-1=m by omega,show m-1≠m+1 by omega,if_neg] at H
        have H':cornerJacobi σ m*cornerScalarInner σ (m+1) (m+1)=cornerJacobi σ m:=by split_ifs at H <;> linarith
        rw [if_pos rfl]
        exact (mul_right_inj' hb.ne').mp (by simpa only [mul_one] using H')
      · rw [if_neg (Ne.symm hn)]
        have hR:cornerJacobi σ n*(if m=n+1 then 1 else 0)=
            (if m=0 then 0 else cornerJacobi σ (m-1)*(if m-1=n then 1 else 0)):=by
          by_cases hm:m=n+1
          · subst m;simp
          · rw [if_neg hm,mul_zero]
            split_ifs with hz he
            · rfl
            · omega
            · simp
        have hR2:(if n=0 then 0 else cornerJacobi σ (n-1)*(if m=n-1 then 1 else 0))=0:=by
          split_ifs with hz he
          · rfl
          · omega
          · simp
        rw [hR,hR2,add_zero] at H
        have H':cornerJacobi σ m*cornerScalarInner σ (m+1) n=0:=by linarith
        exact (mul_eq_zero.mp H').resolve_left hb.ne'

end R587
