module
public import Gap.Recovery.RecoveryBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint
open scoped ENNReal
set_option maxHeartbeats 2000000

/-- Integrate the common nonnegative P28 majorant. The only potentially
nonmeasurable dual norm F is placed last in the lower integral sum.
All six other upper bounds are genuine measurable row functions. -/
theorem phase_P28_aggregate {ι:Type*}(indices:Finset ι)(w:ι→ℝ≥0∞)(T:ℝ)
    (D E F A V X Y J:ι→ℝ→ℝ≥0∞)(U b ζ:ℝ≥0∞)
    (hU:U≠⊤)(hD:∀i∈indices,Measurable (D i))(hE:∀i∈indices,Measurable (E i))
    (hA:∀i∈indices,Measurable (A i))(hV:∀i∈indices,Measurable (V i))
    (hX:∀i∈indices,Measurable (X i))(hY:∀i∈indices,Measurable (Y i))(hJ:∀i∈indices,Measurable (J i)):
    recoveryBracket indices w T (fun i t=>U*(D i t+E i t+F i t+A i t+b*V i t+ζ*(V i t+X i t+Y i t+J i t)))=
      U*(recoveryBracket indices w T D+recoveryBracket indices w T E+recoveryBracket indices w T F+
         recoveryBracket indices w T A+b*recoveryBracket indices w T V+
         ζ*(recoveryBracket indices w T V+recoveryBracket indices w T X+recoveryBracket indices w T Y+recoveryBracket indices w T J)):=by
  let P i t:=D i t+E i t+A i t+b*V i t+ζ*(V i t+X i t+Y i t+J i t)
  have hP (i:ι)(hi:i∈indices):Measurable (P i):=
    ((((hD i hi).add (hE i hi)).add (hA i hi)).add ((hV i hi).const_mul b)).add
      (((((hV i hi).add (hX i hi)).add (hY i hi)).add (hJ i hi)).const_mul ζ)
  have hEq:(fun i t=>U*(D i t+E i t+F i t+A i t+b*V i t+ζ*(V i t+X i t+Y i t+J i t)))=
      fun i t=>U*P i t+U*F i t:=by
    funext i t
    rw [←mul_add]
    unfold P
    ac_rfl
  rw [hEq,recoveryBracket_add _ _ _ (F:=fun i t=>U*P i t) (fun i hi=>(hP i hi).const_mul _),
    recoveryBracket_const_mul _ _ _ hP]
  have hF:recoveryBracket indices w T (fun i t=>U*F i t)=U*recoveryBracket indices w T F:=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_const_mul' _ _ hU]
    ac_rfl
  rw [hF,←mul_add]
  congr 1
  unfold P
  have hDE (i:ι)(hi:i∈indices):Measurable (fun t=>D i t+E i t):=(hD i hi).add (hE i hi)
  have hDEA (i:ι)(hi:i∈indices):Measurable (fun t=>D i t+E i t+A i t):=(hDE i hi).add (hA i hi)
  have hDEAV (i:ι)(hi:i∈indices):Measurable (fun t=>D i t+E i t+A i t+b*V i t):=(hDEA i hi).add ((hV i hi).const_mul _)
  have hVX (i:ι)(hi:i∈indices):Measurable (fun t=>V i t+X i t):=(hV i hi).add (hX i hi)
  have hVXY (i:ι)(hi:i∈indices):Measurable (fun t=>V i t+X i t+Y i t):=(hVX i hi).add (hY i hi)
  have hVXYJ (i:ι)(hi:i∈indices):Measurable (fun t=>V i t+X i t+Y i t+J i t):=(hVXY i hi).add (hJ i hi)
  rw [recoveryBracket_add _ _ _ (F:=fun i t=>D i t+E i t+A i t+b*V i t) hDEAV,
    recoveryBracket_add _ _ _ (F:=fun i t=>D i t+E i t+A i t) hDEA,
    recoveryBracket_add _ _ _ (F:=fun i t=>D i t+E i t) hDE,
    recoveryBracket_add _ _ _ hD,recoveryBracket_const_mul _ _ _ hV,
    recoveryBracket_const_mul _ _ _ hVXYJ,recoveryBracket_add _ _ _ hVXY,
    recoveryBracket_add _ _ _ hVX,recoveryBracket_add _ _ _ hV]
  ac_rfl
end YauGap.Recovery
