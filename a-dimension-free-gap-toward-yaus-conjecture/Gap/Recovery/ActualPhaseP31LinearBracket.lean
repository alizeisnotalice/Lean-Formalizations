module
public import Gap.Recovery.RecoveryBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Endpoint
open scoped ENNReal

theorem recoveryBracket_add_ae (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(T:ℝ)
    {F G:ℕ→ℝ→ℝ≥0∞}(hm:∀i∈I,AEMeasurable (F i) (logTime T)) :
    recoveryBracket I m T (fun i t=>F i t+G i t)=
      recoveryBracket I m T F+recoveryBracket I m T G :=by
  unfold recoveryBracket
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_add_left' (hm i hi),mul_add]

theorem recoveryBracket_const_mul_finite (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(T:ℝ)
    (F:ℕ→ℝ→ℝ≥0∞){a:ℝ≥0∞}(ha:a≠⊤) :
    recoveryBracket I m T (fun i t=>a*F i t)=a*recoveryBracket I m T F:=by
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul' _ _ ha]
  ac_rfl

theorem recoveryBracket_sum_ae {κ:Type*}(I:Finset ℕ)(m:ℕ→ℝ≥0∞)(T:ℝ)(S:Finset κ)
    (F:κ→ℕ→ℝ→ℝ≥0∞)(hm:∀j∈S,∀i∈I,AEMeasurable (F j i) (logTime T)):
    recoveryBracket I m T (fun i t=>∑j∈S,F j i t)=∑j∈S,recoveryBracket I m T (F j) :=by
  unfold recoveryBracket
  calc
    _= ∑i∈I,∑j∈S,m i*(∫⁻t,F j i t∂logTime T) :=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_finsetSum' S (fun j hj=>hm j hj i hi),Finset.mul_sum]
    _=_:=Finset.sum_comm

theorem ofReal_finsetSum_le {κ:Type*}(S:Finset κ)(f:κ→ℝ):
    ENNReal.ofReal (∑j∈S,f j)≤∑j∈S,ENNReal.ofReal (f j) :=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha hI =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl hI)

theorem recoveryBracket_linear_real_bound {κ:Type*}(I:Finset ℕ)(m:ℕ→ℝ≥0∞)(T:ℝ)(S:Finset κ)
    (F:κ→ℕ→ℝ→ℝ)(a:κ→ℝ)(ha:∀j∈S,0≤a j)
    (hm:∀j∈S,∀i∈I,AEMeasurable (fun t=>ENNReal.ofReal (F j i t)) (logTime T))
    (L:ℕ→ℝ→ℝ≥0∞)
    (hL:∀i∈I,∀ᵐt∂logTime T,L i t≤ENNReal.ofReal (∑j∈S,a j*F j i t)):
    recoveryBracket I m T L≤∑j∈S,ENNReal.ofReal (a j)*
        recoveryBracket I m T (fun i t=>ENNReal.ofReal (F j i t)) :=by
  refine (recoveryBracket_mono_ae I m T (G:=fun i t=>∑j∈S,ENNReal.ofReal (a j)*ENNReal.ofReal (F j i t)) ?_).trans ?_
  · intro i hi
    filter_upwards [hL i hi] with t ht
    refine ht.trans ((ofReal_finsetSum_le S (fun j=>a j*F j i t)).trans_eq ?_)
    apply Finset.sum_congr rfl
    intro j hj
    exact ENNReal.ofReal_mul (ha j hj)
  · rw [recoveryBracket_sum_ae I m T S _ (fun j hj i hi=>(hm j hj i hi).const_mul _)]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    exact recoveryBracket_const_mul_finite I m T _ ENNReal.ofReal_ne_top
end YauGap.Recovery
