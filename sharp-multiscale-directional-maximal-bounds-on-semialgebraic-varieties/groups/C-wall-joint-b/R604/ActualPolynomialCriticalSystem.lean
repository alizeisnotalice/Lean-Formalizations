module
public import R604.ActualPurePowerCriticalCount
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def ambientCoordinateUnit {n:ℕ}(i:Fin n):Ambient n:=
  WithLp.toLp 2 (Pi.single i 1)

theorem ambientCoordinateUnit_eval {n:ℕ}(i j:Fin n):
    ambientCoordinateUnit i j=if j=i then 1 else 0:=by simp [ambientCoordinateUnit,Pi.single_apply]

theorem mvPoly_eval_coordinate_derivative {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n)(i:Fin n):
    HasDerivAt (fun t:ℝ=>saEval p (x+t • ambientCoordinateUnit i))
      (saEval (MvPolynomial.pderiv i p) x) 0:=by
  induction p using MvPolynomial.induction_on with
  | C c=>
    simp only [MvPolynomial.pderiv_C,saEval,MvPolynomial.eval_C,map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq=>
    simpa only [map_add,saEval] using hp.fun_add hq
  | mul_X p j hp=>
    have H:HasDerivAt (fun t:ℝ=>saEval (MvPolynomial.X j) (x+t • ambientCoordinateUnit i))
        (saEval (MvPolynomial.pderiv i (MvPolynomial.X j)) x) 0:=by
      have hd:HasDerivAt (fun t:ℝ=>x j+t*ambientCoordinateUnit i j) (ambientCoordinateUnit i j) 0:=by
        simpa using (hasDerivAt_id (0:ℝ)).mul_const (ambientCoordinateUnit i j) |>.const_add (x j)
      by_cases hj:j=i
      · subst j
        simpa [saEval,ambientCoordinateUnit_eval] using hd
      · simpa [saEval,ambientCoordinateUnit_eval,hj,MvPolynomial.pderiv_X_of_ne hj] using hd
    have HH:=hp.mul H
    convert hp.fun_mul H using 1
    · funext t
      simp [saEval]
    · simp only [saEval,MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X]
      simp [mul_comm,add_comm]

theorem mvPoly_totalDegree_pderiv_le {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(i:Fin n):
    (MvPolynomial.pderiv i p).totalDegree≤p.totalDegree:=by
  have H:∀T⊆p.support,
      (∑u∈T,MvPolynomial.pderiv i (MvPolynomial.monomial u (p.coeff u))).totalDegree≤p.totalDegree:=by
    intro T hT
    induction T using Finset.induction_on with
    | empty=>simp
    | insert u T hu ih=>
      rw [Finset.sum_insert hu]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · rw [MvPolynomial.pderiv_monomial]
        apply (MvPolynomial.totalDegree_monomial_le _ _).trans
        have hU:=MvPolynomial.le_totalDegree (hT (Finset.mem_insert_self _ _))
        apply le_trans _ hU
        change (u-Finsupp.single i 1).sum (fun _ j=>j)≤u.sum (fun _ j=>j)
        rw [Finsupp.sum_fintype (u-Finsupp.single i 1) (fun _ j=>j) (fun _=>rfl),
          Finsupp.sum_fintype u (fun _ j=>j) (fun _=>rfl)]
        exact Finset.sum_le_sum (fun j _=>Nat.sub_le _ _)
      · exact ih (fun j hj=>hT (Finset.mem_insert_of_mem hj))
  conv_lhs=>rw [p.as_sum,map_sum]
  exact H p.support (fun _ h=>h)

def pureEvenPenalty {n:ℕ}(L:ℕ):MvPolynomial (Fin n) ℝ:=
  ∑i:Fin n,MvPolynomial.X i^(2*L+2)

theorem pureEvenPenalty_derivative {n:ℕ}(L:ℕ)(i:Fin n):
    MvPolynomial.pderiv i (pureEvenPenalty (n:=n) L)=
      MvPolynomial.C (2*(L:ℝ)+2)*MvPolynomial.X i^(2*L+1):=by
  unfold pureEvenPenalty
  rw [map_sum,Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X_self,mul_one]
    rw [show 2*L+2-1=2*L+1 by omega]
    congr 1
    rw [←map_natCast (MvPolynomial.C : ℝ→+*MvPolynomial (Fin n) ℝ)]
    congr 1
    push_cast
    ring
  · intro j hj hji
    rw [MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X_of_ne hji,mul_zero]
  · simp

def penalizedWallPolynomial {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ):
    MvPolynomial (Fin n) ℝ:=P^2-MvPolynomial.C ε*pureEvenPenalty L

theorem penalizedWallPolynomial_eval {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ)(x:Ambient n):
    saEval (penalizedWallPolynomial P L ε) x=(saEval P x)^2-ε*(∑i:Fin n,x i^(2*L+2)):=by
  unfold penalizedWallPolynomial pureEvenPenalty saEval
  simp [map_sub,map_mul,map_pow,map_sum]

def penalizedWallCriticalRHS {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ)(i:Fin n):
    MvPolynomial (Fin n) ℝ:=
  MvPolynomial.C ((ε*(2*(L:ℝ)+2))⁻¹)*MvPolynomial.pderiv i (P^2)

theorem penalizedWallCriticalRHS_degree {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ)
    (hP:P.totalDegree≤L)(i:Fin n):
    (penalizedWallCriticalRHS P L ε i).totalDegree<2*L+1:=by
  unfold penalizedWallCriticalRHS
  apply lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) 
  rw [MvPolynomial.totalDegree_C,zero_add]
  have H:=(mvPoly_totalDegree_pderiv_le (P^2) i).trans (MvPolynomial.totalDegree_pow P 2)
  omega

theorem penalizedWallCritical_equation {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ)
    (hε:0<ε)(x:Ambient n)(hMax:IsLocalMax (saEval (penalizedWallPolynomial P L ε)) x)(i:Fin n):
    x i^(2*L+1)=saEval (penalizedWallCriticalRHS P L ε i) x:=by
  let f:ℝ→Ambient n:=fun t=>x+t • ambientCoordinateUnit i
  have hf:ContinuousAt f 0:=by unfold f;fun_prop
  have hf0:f 0=x:=by simp [f]
  have hM:IsLocalMax (saEval (penalizedWallPolynomial P L ε) ∘ f) 0:=
    (hf0.symm ▸ hMax).comp_continuous hf
  have hD:=mvPoly_eval_coordinate_derivative (penalizedWallPolynomial P L ε) x i
  have hZero:saEval (MvPolynomial.pderiv i (penalizedWallPolynomial P L ε)) x=0:=
    hD.deriv.symm.trans hM.deriv_eq_zero
  rw [penalizedWallPolynomial,map_sub,MvPolynomial.pderiv_C_mul,pureEvenPenalty_derivative] at hZero
  unfold saEval at hZero
  simp only [map_sub,map_mul,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X] at hZero
  unfold penalizedWallCriticalRHS saEval
  rw [map_mul,MvPolynomial.eval_C]
  have hC:ε*(2*(L:ℝ)+2)≠0:=mul_ne_zero hε.ne' (by positivity)
  field_simp [hC]
  linarith

theorem actual_penalizedWall_critical_count {n:ℕ}(P:MvPolynomial (Fin n) ℝ)(L:ℕ)(ε:ℝ)
    (hP:P.totalDegree≤L)(hε:0<ε):
    let C:={x:Ambient n|IsLocalMax (saEval (penalizedWallPolynomial P L ε)) x}
    Finite C∧Nat.card C≤(2*L+1)^n:=by
  let C:={x:Ambient n|IsLocalMax (saEval (penalizedWallPolynomial P L ε)) x}
  let S:={x:Ambient n|∀i,x i^(2*L+1)=saEval (penalizedWallCriticalRHS P L ε i) x}
  have H:=actualPurePower_solution_count (n:=n) (K:=2*L+1) (by omega)
    (penalizedWallCriticalRHS P L ε) (penalizedWallCriticalRHS_degree P L ε hP)
  have hSub:C⊆S:=fun x hx i=>penalizedWallCritical_equation P L ε hε x hx i
  haveI:Finite S:=H.1
  let f:C→S:=fun x=>⟨x.val,hSub x.property⟩
  have hf:Function.Injective f:=fun x y h=>Subtype.ext (congrArg (fun z:S=>z.val) h)
  exact ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans H.2⟩

end
end R604
