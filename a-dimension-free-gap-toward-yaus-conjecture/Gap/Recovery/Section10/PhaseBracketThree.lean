module
public import Gap.Recovery.RecoveryBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Selection Endpoint
open scoped ENNReal
theorem recoveryBracket_three {X:Type*}[MeasurableSpace X](τ:Measure X)[SFinite τ]
    (I:Finset ℕ)(w:ℕ→ℝ≥0∞)(T:ℝ)
    (A B D F:ℕ→ℝ→X→ℝ≥0∞)
    (hA:∀i∈I,Measurable (Function.uncurry (A i)))
    (hB:∀i∈I,Measurable (Function.uncurry (B i)))
    (hD:∀i∈I,Measurable (Function.uncurry (D i)))
    (hF:∀i∈I,∀t,∀ᵐx∂τ,F i t x≤3*(A i t x+B i t x+D i t x)):
    recoveryBracket I w T (fun i t=>∫⁻x,F i t x∂τ)≤
      3*(recoveryBracket I w T (fun i t=>∫⁻x,A i t x∂τ)+
      recoveryBracket I w T (fun i t=>∫⁻x,B i t x∂τ)+recoveryBracket I w T (fun i t=>∫⁻x,D i t x∂τ)):=by
  refine (recoveryBracket_mono_ae I w T (G:=fun i t=>3*((∫⁻x,A i t x∂τ)+(∫⁻x,B i t x∂τ)+(∫⁻x,D i t x∂τ))) ?_).trans_eq ?_
  · intro i hi
    filter_upwards [] with t
    have ha:Measurable (A i t):=(hA i hi).comp (measurable_const.prodMk measurable_id)
    have hb:Measurable (B i t):=(hB i hi).comp (measurable_const.prodMk measurable_id)
    have hd:Measurable (D i t):=(hD i hi).comp (measurable_const.prodMk measurable_id)
    refine (lintegral_mono_ae (hF i hi t)).trans_eq ?_
    have hm:Measurable (fun x=>A i t x+B i t x+D i t x):=(ha.add hb).add hd
    rw [lintegral_const_mul (μ:=τ) 3 hm,lintegral_add_right (fun x=>A i t x+B i t x) hd,lintegral_add_right (A i t) hb]
  · unfold recoveryBracket
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have ha:Measurable (fun t=>∫⁻x,A i t x∂τ):=(hA i hi).lintegral_prod_right'
    have hb:Measurable (fun t=>∫⁻x,B i t x∂τ):=(hB i hi).lintegral_prod_right'
    have hd:Measurable (fun t=>∫⁻x,D i t x∂τ):=(hD i hi).lintegral_prod_right'
    have hm:Measurable (fun t=>(∫⁻x,A i t x∂τ)+(∫⁻x,B i t x∂τ)+(∫⁻x,D i t x∂τ)):=(ha.add hb).add hd
    rw [lintegral_const_mul (μ:=logTime T) 3 hm,lintegral_add_right (fun t=>(∫⁻x,A i t x∂τ)+(∫⁻x,B i t x∂τ)) hd,
      lintegral_add_right (fun t=>∫⁻x,A i t x∂τ) hb]
    simp only [mul_add]
    congr 1 <;> ac_rfl
end YauGap.Recovery
