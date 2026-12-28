module
public import R545.ActualFejerSequence

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actualFejerMixture_lift_sum {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C)(ξ:EVec (d+1)):
    fourierMeasure ((actualFejerMixture X).map (paraboloidMap (d:=d))) ξ=
      ∑'n,(fejerSequenceWeight n:ℂ)*fourierMeasure ((X n).law.map (paraboloidMap (d:=d))) ξ:=by
  let w:=fejerSequenceWeight
  let F:=paraboloidMap (d:=d)
  letI:=actualFejerMixture_probability X
  have hF:Measurable F:=(paraboloidMap_continuous d).measurable
  have hMap:(actualFejerMixture X).map F=Measure.sum (fun n=>ENNReal.ofReal (w n)•((X n).law.map F)):=by
    unfold actualFejerMixture countablePositiveSum
    rw[Measure.map_sum hF.aemeasurable]
    congr 1
    funext n
    rw[Measure.map_smul _ hF.aemeasurable]
  have hI:=fourierPhase_integrable ξ ((actualFejerMixture X).map F)
  rw[hMap] at hI
  rw[hMap,fourierMeasure,charFun_apply,integral_sum_measure hI]
  apply tsum_congr
  intro n
  rw[integral_smul_measure,ENNReal.toReal_ofReal (fejerSequenceWeight_pos n).le]
  rfl

theorem actualFejerMixture_real_peak {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C)
    (hEarlier:∀i j,i<j→∀t≥(X j).N,
      ‖fourierMeasure ((X i).law.map (paraboloidMap (d:=d))) (graphAppend 0 t)‖≤fejerSequenceWeight j/32)
    (n l:ℕ)(hl:1≤l)(hlM:2*l≤(X n).M):
    (fourierMeasure ((actualFejerMixture X).map (paraboloidMap (d:=d)))
      (graphAppend 0 ((X n).N*l))).re≥fejerSequenceWeight n/16:=by
  let t:ℝ:=(X n).N*l
  let ξ:=graphAppend (0:EVec d) t
  let w:=fejerSequenceWeight
  let f(i:ℕ):ℂ:=(w i:ℂ)*fourierMeasure ((X i).law.map (paraboloidMap (d:=d))) ξ
  have hNorm(i:ℕ):‖f i‖≤w i:=by
    letI:IsProbabilityMeasure (X i).law:=(X i).prob
    letI:IsProbabilityMeasure ((X i).law.map (paraboloidMap (d:=d))):=
      (Measure.isProbabilityMeasure_map_iff (paraboloidMap_continuous d).measurable.aemeasurable).2 inferInstance
    dsimp only[f]
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerSequenceWeight_pos i).le]
    exact mul_le_of_le_one_right (fejerSequenceWeight_pos i).le
      ((norm_charFun_le _).trans_eq (by simp[Measure.real]))
  have hSumNorm:Summable (fun i=>‖f i‖):=
    fejerSequenceWeight_summable.of_nonneg_of_le (fun i=>norm_nonneg _) hNorm
  have hSum:Summable f:=hSumNorm.of_norm
  have ht:(X n).N≤t:=by
    dsimp[t]
    have hlR:1≤(l:ℝ):=by exact_mod_cast hl
    simpa using mul_le_mul_of_nonneg_left hlR ((by norm_num:0≤(1:ℝ)).trans (X n).hN)
  have hBefore:‖∑i∈Finset.range n,f i‖≤w n/32:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑i∈Finset.range n,w i*(w n/32):=Finset.sum_le_sum (fun i hi=>by
        dsimp only[f]
        rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerSequenceWeight_pos i).le]
        exact mul_le_mul_of_nonneg_left (hEarlier i n (Finset.mem_range.mp hi) t ht) (fejerSequenceWeight_pos i).le)
      _=(∑i∈Finset.range n,w i)*(w n/32):=by rw[Finset.sum_mul]
      _≤_:=by
        refine (mul_le_mul_of_nonneg_right
          ((fejerSequenceWeight_summable.sum_le_tsum (Finset.range n) (fun i _=>(fejerSequenceWeight_pos i).le)).trans_eq
            fejerSequenceWeight_sum) (by have hh:=fejerSequenceWeight_pos n;positivity)).trans_eq (one_mul _)
  have hTail:‖∑'j:ℕ,f (j+n+1)‖≤w n/63:=by
    let S:=fun j:ℕ=>‖f (j+n+1)‖
    have hS:Summable S:=hSumNorm.comp_injective (fun j k h=>by omega)
    have hW:Summable (fun j:ℕ=>w (j+n+1)):=
      fejerSequenceWeight_summable.comp_injective (fun j k h=>by omega)
    exact (norm_tsum_le_tsum_norm hS).trans ((hS.tsum_le_tsum (fun j=>hNorm (j+n+1)) hW).trans_eq
      (fejerSequenceWeight_tail n))
  have hPeak:(w n)*(1/8:ℝ)≤(f n).re:=by
    dsimp only[f]
    rw[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left ((X n).peak l hlM) (fejerSequenceWeight_pos n).le
  have hSplit:(∑'i,f i)=(∑i∈Finset.range n,f i)+f n+∑'j,f (j+n+1):=by
    have hh:=(hSum.sum_add_tsum_nat_add (n+1)).symm
    simpa [Finset.sum_range_succ,Nat.add_assoc] using hh
  rw[actualFejerMixture_lift_sum]
  change (∑'i,f i).re≥_
  rw[hSplit,Complex.add_re,Complex.add_re]
  have h1:= (Complex.abs_re_le_norm (∑i∈Finset.range n,f i)).trans hBefore
  have h2:= (Complex.abs_re_le_norm (∑'j,f (j+n+1))).trans hTail
  linarith [(abs_le.mp h1).1,(abs_le.mp h2).1,fejerSequenceWeight_pos n]

theorem actualFejerMixture_lift_supported {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C):
    ∀ᵐx∂((actualFejerMixture X).map (paraboloidMap (d:=d))),‖x‖≤6:=by
  have hF:= (paraboloidMap_continuous d).measurable
  rw[ae_map_iff hF.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards[(show ∀ᵐx∂actualFejerMixture X,x∈closedBall 0 2 from ae_iff.mpr (actualFejerMixture_supported X))] with x hx
  have h:‖x‖≤2:=by simpa[mem_closedBall,dist_zero_right] using hx
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num:0≤(6:ℝ))).mp
  rw[paraboloidMap,graphMap,graphAppend_norm_sq]
  have h2:‖x‖^2≤4:=by nlinarith[norm_nonneg x]
  have h4:(‖x‖^2)^2≤16:=by nlinarith[sq_nonneg ‖x‖]
  linarith

end
end R545.Actual
