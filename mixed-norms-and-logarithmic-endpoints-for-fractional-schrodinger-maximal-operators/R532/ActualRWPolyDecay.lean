module
public import R532.ActualRWPolyWeighted
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem rwPoly_weighted_decay:
    ∃A:ℝ,0<A∧∀S:Finset ℤ,∀c:ℤ→ℂ,
      Integrable (fun x=>(1/(1+|x|)^2)*‖rwPoly S c x‖^2)∧
      (∫x,(1/(1+|x|)^2)*‖rwPoly S c x‖^2)≤A*∑ n∈S,‖c n‖^2:=by
  let A:=1+4*(∑' n:ℤ,1/(1+|(n:ℝ)|)^2)
  have hSer:0≤∑' n:ℤ,1/(1+|(n:ℝ)|)^2:=tsum_nonneg (fun _=>by positivity)
  have hA:0<A:=by unfold A;positivity
  refine ⟨A,hA,?_⟩
  intro S c
  let E:ℝ:=∑ n∈S,‖c n‖^2
  let M:ℝ:=∑ n∈S,‖c n‖
  have hM:0≤M:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hE:0≤E:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let G:ℝ→ℝ:=fun x=>(1/(1+|x|)^2)*‖rwPoly S c x‖^2
  have hC:Continuous (fun x:ℝ=>1/(1+|x|)^2):=
    continuous_const.div ((continuous_const.add continuous_abs).pow 2) (fun _=>by positivity)
  have hG:Continuous G:=hC.mul ((rwPoly_continuous S c).norm.pow 2)
  have hDecay:Integrable (fun x:ℝ=>1/(1+|x|)^2):=by
    have H:=integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by simp)
    convert H using 1
    funext x
    rw [Real.norm_eq_abs,show -(2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two,one_div]
  have hInt:Integrable G:=by
    apply (hDecay.mul_const (M^2)).mono' hG.aestronglyMeasurable
    apply ae_of_all
    intro x
    have H:‖rwPoly S c x‖^2≤M^2:=pow_le_pow_left₀ (norm_nonneg _) (rwPoly_norm_bound S c x) _
    change ‖G x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp[G];positivity)]
    change (1/(1+|x|)^2)*‖rwPoly S c x‖^2≤_
    exact mul_le_mul_of_nonneg_left H (by positivity)
  refine ⟨hInt,?_⟩
  have hUnit(n:ℤ):(∫ x in (n:ℝ)..(n:ℝ)+1,G x)≤4/(1+|(n:ℝ)|)^2*E:=by
    have hW(x:ℝ)(hx:x∈Icc (n:ℝ) ((n:ℝ)+1)):
        (1/(1+|x|)^2)≤4/(1+|(n:ℝ)|)^2:=by
      have hxN:|(n:ℝ)-x| ≤1:=abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have hN:|(n:ℝ)| ≤1+|x|:=by
        have H:=abs_add_le ((n:ℝ)-x) x
        rw [sub_add_cancel] at H
        exact H.trans (add_le_add hxN le_rfl)
      have H₁:1+|(n:ℝ)| ≤2*(1+|x|):=by linarith only [hN,abs_nonneg x]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      simp only [one_mul]
      nlinarith only [pow_le_pow_left₀ (show 0≤1+|(n:ℝ)| by positivity) H₁ 2]
    have hC:Continuous (fun x=> (4/(1+|(n:ℝ)|)^2)*‖rwPoly S c x‖^2):=
      continuous_const.mul ((rwPoly_continuous S c).norm.pow 2)
    calc
      _≤∫x in (n:ℝ)..(n:ℝ)+1, (4/(1+|(n:ℝ)|)^2)*‖rwPoly S c x‖^2:=
        intervalIntegral.integral_mono_on (by linarith) (hG.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
          (fun x hx=>mul_le_mul_of_nonneg_right (hW x hx) (sq_nonneg _))
      _=_:=by rw [intervalIntegral.integral_const_mul,rwPoly_integral_unit]
  have hSum:=hInt.hasSum_intervalIntegral 0
  simp only [zero_add] at hSum
  change (∫x,G x)≤A*E
  rw [←hSum.tsum_eq]
  have hBound:Summable (fun n:ℤ=>4/(1+|(n:ℝ)|)^2*E):=by
    convert (rwPoly_series_weight_summable.mul_left (4)).mul_right E using 1
    funext n
    ring
  apply (Summable.tsum_le_tsum hUnit hSum.summable hBound).trans
  have hEq:(∑' n:ℤ,4/(1+|(n:ℝ)|)^2*E)=(4*(∑' n:ℤ,1/(1+|(n:ℝ)|)^2))*E:=by
    simp_rw [div_eq_mul_inv,one_mul]
    rw [tsum_mul_right,tsum_mul_left]
  rw [hEq]
  unfold A
  nlinarith only [hE]


end
end R532
