module
public import R533.ActualContactAnalyticDerivative
public import Mathlib.Basic.Complex.Basic

@[expose] public section
namespace R533.Actual
open Complex Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section

namespace ContactExpr

variable {F R U:Type*}[Field F]

def natPower (p:ContactExpr F R U):ℕ→ContactExpr F R U
  | 0=>.const 1
  | n+1=>.mul (natPower p n) p

theorem eval_natPower {K:Type*}[Field K](ι:F→+*K)(x:R→K)(u:U→K)(p:ContactExpr F R U)(n:ℕ):
    eval ι x u (natPower p n)=(eval ι x u p)^n:=by
  induction n with
  | zero=>simp[natPower,eval]
  | succ n ih=>simp[natPower,eval,ih,pow_succ]

def intUnitPower (i:U):ℤ→ContactExpr F R U
  | .ofNat n=>natPower (.unitVar i) n
  | .negSucc n=>natPower (.invVar i) (n+1)

theorem eval_intUnitPower {K:Type*}[Field K](ι:F→+*K)(x:R→K)(u:U→K)(i:U)(n:ℤ):
    eval ι x u (intUnitPower i n)=(u i)^n:=by
  cases n with
  | ofNat n=>simp[intUnitPower,eval_natPower,eval]
  | negSucc n=>simp[intUnitPower,eval_natPower,eval,zpow_negSucc,inv_pow]

def listExprSum {J:Type*}(p:J→ContactExpr F R U):List J→ContactExpr F R U
  | []=>.const 0
  | j::l=>.add (p j) (listExprSum p l)

theorem eval_listExprSum {K J:Type*}[Field K](ι:F→+*K)(x:R→K)(u:U→K)(p:J→ContactExpr F R U)(l:List J):
    eval ι x u (listExprSum p l)=(l.map (fun j=>eval ι x u (p j))).sum:=by
  induction l with
  | nil=>simp[listExprSum,eval]
  | cons j l ih=>simp[listExprSum,eval,ih]

def finiteExprSum {J:Type*}[Fintype J](p:J→ContactExpr F R U):ContactExpr F R U:=
  listExprSum p Finset.univ.toList

theorem eval_finiteExprSum {K J:Type*}[Field K][Fintype J](ι:F→+*K)(x:R→K)(u:U→K)(p:J→ContactExpr F R U):
    eval ι x u (finiteExprSum p)=∑j,eval ι x u (p j):=by
  classical
  rw[finiteExprSum,eval_listExprSum]
  rw[←List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  
end ContactExpr

abbrev FourContactExpr:=ContactExpr ℚ (Fin 3) (Option (Fin 2))

def fourContactWeight (i:Fin 4):FourContactExpr:=
  Fin.cases (.add (.const 1) (.mul (.const (-1)) (ContactExpr.finiteExprSum ContactExpr.realVar)))
    ContactExpr.realVar i

def fourContactW {K:Type*}[Field K](x:Fin 3→K):Fin 4→K:=
  Fin.cases (1-∑j,x j) x

def fourContactPhase (i:Fin 4)(inv:Bool):FourContactExpr:=
  ![.const 1,.const 1,
    if inv then .invVar (some 0) else .unitVar (some 0),
    if inv then .invVar (some 1) else .unitVar (some 1)] i

def fourContactV {K:Type*}[Field K](u:Fin 2→K):Fin 4→K:=![1,1,u 0,u 1]

theorem fourContactWeight_eval {K:Type*}[Field K][CharZero K](x:Fin 3→K)(u:Fin 2→K)(z:K)(i:Fin 4):
    contactEval (Rat.castHom K) (fourContactWeight i) x u z=fourContactW x i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · unfold contactEval fourContactWeight fourContactW
    simp[ContactExpr.eval,ContactExpr.eval_finiteExprSum,sub_eq_add_neg]
  · simp[contactEval,fourContactWeight,fourContactW,ContactExpr.eval]

theorem fourContactPhase_eval {K:Type*}[Field K][CharZero K](x:Fin 3→K)(u:Fin 2→K)(z:K)(i:Fin 4)(inv:Bool):
    contactEval (Rat.castHom K) (fourContactPhase i inv) x u z=
      if inv then (fourContactV u i)⁻¹ else fourContactV u i:=by
  fin_cases i <;> cases inv <;> simp[contactEval,fourContactPhase,fourContactV,ContactExpr.eval,contactUnitValues]

/-- Literal rational Laurent expression from §9.1 of the manuscript. -/
def fourContactE (n:Fin 4→ℤ):FourContactExpr:=
  ContactExpr.finiteExprSum (fun i:Fin 4=>ContactExpr.finiteExprSum (fun j:Fin 4=>
    .mul (.mul (.mul (.mul (fourContactWeight i) (fourContactWeight j)) (fourContactPhase i false))
       (fourContactPhase j true)) (ContactExpr.intUnitPower none (n i-n j))))

theorem fourContactE_eval {K:Type*}[Field K][CharZero K](n:Fin 4→ℤ)(x:Fin 3→K)(u:Fin 2→K)(z:K):
    contactEval (Rat.castHom K) (fourContactE n) x u z=
      ∑i,∑j,fourContactW x i*fourContactW x j*(fourContactV u i)/(fourContactV u j)*z^(n i-n j):=by
  unfold fourContactE
  simp only[contactEval,ContactExpr.eval_finiteExprSum,ContactExpr.eval,ContactExpr.eval_intUnitPower,contactUnitValues,Option.elim_none]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw[←contactEval,←contactEval,←contactEval,←contactEval,fourContactWeight_eval,fourContactWeight_eval,
     fourContactPhase_eval,fourContactPhase_eval]
  simp[div_eq_mul_inv]

def fourContactCoefficients (x:Fin 3→ℝ)(u:Fin 2→ℂ):Fin 4→ℂ:=
  fun i=>(fourContactW (fun j=>(x j:ℂ)) i)*fourContactV u i

theorem fourContactW_real (x:Fin 3→ℝ)(i:Fin 4):
    fourContactW (fun j=>(x j:ℂ)) i=((fourContactW (K:=ℝ) x i:ℝ):ℂ):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp[fourContactW]
  · simp[fourContactW]

theorem fourContactV_norm (u:Fin 2→ℂ)(hu:∀j,‖u j‖=1)(i:Fin 4):
    ‖fourContactV u i‖=1:=by fin_cases i <;> simp[fourContactV,hu]

theorem fourContactE_actual (n:Fin 4→ℤ)(x:Fin 3→ℝ)(u:Fin 2→ℂ)(z:ℂ)
    (hu:∀j,‖u j‖=1)(hz:‖z‖=1):
    contactEval (Rat.castHom ℂ) (fourContactE n) (fun j=>(x j:ℂ)) u z=
      (‖evalLaurent n (fourContactCoefficients x u) z‖^2:ℝ):=by
  rw[fourContactE_eval,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have hz0:z≠0:=by intro H;simp[H] at hz
  have Hc (v:ℂ)(hv:‖v‖=1):conj v=v⁻¹:=by
    have hv0:v≠0:=by intro H;simp[H] at hv
    calc
      conj v = (v * conj v) * v⁻¹ := by field_simp
      _ = v⁻¹ := by rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,hv];norm_num
  unfold evalLaurent
  simp only[map_sum,map_mul,map_zpow₀,Finset.sum_mul,Finset.mul_sum,fourContactCoefficients]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only[fourContactW_real,Complex.conj_ofReal,Hc z hz,Hc _ (fourContactV_norm u hu j)]
  rw[inv_zpow,sub_eq_add_neg,zpow_add₀ hz0,zpow_neg,div_eq_mul_inv]
  ring

end
end R533.Actual
