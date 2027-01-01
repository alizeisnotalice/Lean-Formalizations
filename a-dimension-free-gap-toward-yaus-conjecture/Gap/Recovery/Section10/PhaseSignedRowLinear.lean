module
public import Gap.Recovery.Section10.PhaseSignedRowBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint
open scoped ENNReal

theorem phase_row_integrable_of_bracket {ι:Type*}(I:Finset ι)(m:ι→ℝ)(hm:∀i∈I,0<m i)(T:ℝ)
    (g:ι→ℝ→ℝ)(hgm:∀i∈I,AEMeasurable (g i) (logTime T))
    (hB:recoveryBracket I (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal |g i t|)<⊤):
    ∀i∈I,Integrable (g i) (logTime T):=by
  intro i hi
  have hRow:ENNReal.ofReal (m i)*(∫⁻t,ENNReal.ofReal |g i t|∂logTime T)≤
      recoveryBracket I (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal |g i t|):=by
    unfold recoveryBracket
    exact Finset.single_le_sum (f:=fun i=>ENNReal.ofReal (m i)*(∫⁻t,ENNReal.ofReal |g i t|∂logTime T)) (fun _ _=>zero_le) hi
  have hFinite:(∫⁻t,ENNReal.ofReal |g i t|∂logTime T)<⊤:=by
    by_contra hn
    have hEq:=top_unique (le_of_not_gt hn)
    rw [hEq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hm i hi)).ne'] at hRow
    exact (not_lt_of_ge hRow) hB
  exact ⟨(hgm i hi).aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs] using hFinite⟩

theorem phase_row_sum_add {ι:Type*}(I:Finset ι)(m:ι→ℝ)(hm:∀i∈I,0<m i)(T:ℝ)
    (g q:ι→ℝ→ℝ)(hg:∀i∈I,AEMeasurable (g i) (logTime T))(hq:∀i∈I,AEMeasurable (q i) (logTime T))
    (hG:recoveryBracket I (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal |g i t|)<⊤)
    (hQ:recoveryBracket I (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal |q i t|)<⊤):
    (∑i∈I,m i*(∫t,g i t+q i t∂logTime T))=(∑i∈I,m i*(∫t,g i t∂logTime T))+
      ∑i∈I,m i*(∫t,q i t∂logTime T):=by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_add (phase_row_integrable_of_bracket I m hm T g hg hG i hi)
      (phase_row_integrable_of_bracket I m hm T q hq hQ i hi),mul_add]
end YauGap.Recovery
