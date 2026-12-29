module
public import R532.ActualCFJLZKernelMoments

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual positive weight w_T of the CFJLZ tube, with physical slope
and intercept. -/
def tubeWeight (W v b:ℝ)(N:ℕ)(z:Plane):ℝ :=
  1/(1+|z 0+v*z 1-b|/W)^N

theorem tubeWeight_pos {W:ℝ}(hW:0 < W)(v b:ℝ)(N:ℕ)(z:Plane):
    0 < tubeWeight W v b N z:=by
  unfold tubeWeight; positivity

theorem tubeWeight_le_one {W:ℝ}(hW:0 < W)(v b:ℝ)(N:ℕ)(z:Plane):
    tubeWeight W v b N z ≤ 1:=by
  unfold tubeWeight
  rw [div_le_iff₀ (by positivity)]
  simpa using (one_le_pow₀ (show 1 ≤ 1+|z 0+v*z 1-b|/W by linarith [div_nonneg (abs_nonneg (z 0+v*z 1-b)) hW.le]) (n:=N))

theorem tubeWeight_continuous {W:ℝ}(hW:0 < W)(v b:ℝ)(N:ℕ):
    Continuous (tubeWeight W v b N):=by
  unfold tubeWeight
  have h:Continuous (fun z:Plane=>(1+|z 0+v*z 1-b|/W)^N):=by fun_prop
  exact continuous_const.div h (fun z=>pow_ne_zero _ (by positivity))

theorem tubeShearDifference {v u A C:ℝ}(hA:0 < A)(hC:1 ≤ C)
    (hv:|u-v| ≤ C/A)(z:Plane):
    |z 0+u*z 1| ≤ C*shearDistance v A z:=by
  rw [show z 0+u*z 1=(z 0+v*z 1)+(u-v)*z 1 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h₁:=mul_le_mul_of_nonneg_right hv (abs_nonneg (z 1))
  have h₂:=mul_le_mul_of_nonneg_right hC (abs_nonneg (z 0+v*z 1))
  unfold shearDistance
  nlinarith [h₁,h₂,show (C/A)*|z 1|=C*(|z 1|/A) by ring]

theorem physicalWeightFactor_one_le {C v A H:ℝ}(hC:0 ≤ C)(hA:0 < A)(hH:0 < H)(N:ℕ)(z:Plane):
    1 ≤ (1+C*shearDistance v A z/H)^N:=by
  have h:=div_nonneg (mul_nonneg hC (shearDistance_nonneg v hA.le z)) hH.le
  exact one_le_pow₀ (by linarith)

theorem tubeWeight_comparable {W v u A H C:ℝ}(hA:0 < A)(hH:0 < H)(hWH:H ≤ W)
    (hC:1 ≤ C)(hv:|u-v| ≤ C/A)(b:ℝ)(N:ℕ):
    weightComparable (tubeWeight W u b N) C v A H N:=by
  have hW:0 < W:=hH.trans_le hWH
  have hc:0 ≤ C:=zero_le_one.trans hC
  intro x y
  let X:=1+|x 0+u*x 1-b|/W
  let Y:=1+|y 0+u*y 1-b|/W
  let E:=1+C*shearDistance v A (y-x)/H
  have hY:1 ≤ Y:=by dsimp [Y]; linarith [div_nonneg (abs_nonneg (y 0+u*y 1-b)) hW.le]
  have hX:0 < X:=by dsimp [X]; positivity
  have hYp:0 < Y:=zero_lt_one.trans_le hY
  have hz:=tubeShearDifference hA hC hv (x-y)
  rw [show shearDistance v A (x-y)=shearDistance v A (y-x) by rw [show x-y=-(y-x) by abel,shearDistance_neg]] at hz
  have hdist:|x 0+u*x 1-b| ≤ |y 0+u*y 1-b|+C*shearDistance v A (y-x):=by
    have h:=abs_add_le (y 0+u*y 1-b) ((x-y) 0+u*(x-y) 1)
    rw [show y 0+u*y 1-b+((x-y) 0+u*(x-y) 1)=x 0+u*x 1-b by simp [PiLp.sub_apply]; ring] at h
    linarith
  have hE:0 ≤ C*shearDistance v A (y-x)/H:=div_nonneg (mul_nonneg hc (shearDistance_nonneg v hA.le _)) hH.le
  have hu:C*shearDistance v A (y-x)/W ≤ C*shearDistance v A (y-x)/H:=
    div_le_div_of_nonneg_left (mul_nonneg hc (shearDistance_nonneg v hA.le _)) hH hWH
  have hxy:X ≤ E*Y:=by
    have h₁:|x 0+u*x 1-b|/W ≤ (|y 0+u*y 1-b|+C*shearDistance v A (y-x))/W:=
      div_le_div_of_nonneg_right hdist hW.le
    rw [add_div] at h₁
    have h₂:=mul_le_mul_of_nonneg_left hY hE
    dsimp [X,E] at *
    linarith only [h₁,hu,h₂,show Y=1+|y 0+u*y 1-b|/W by rfl,
      show (1+C*shearDistance v A (y-x)/H)*Y=Y+C*shearDistance v A (y-x)/H*Y by ring]
  have hpow:=pow_le_pow_left₀ hX.le hxy N
  change 1/Y^N ≤ E^N*(1/X^N)
  rw [mul_pow] at hpow
  field_simp [hX.ne',hYp.ne']
  nlinarith only [hpow]

theorem comparable_sum {ι:Type*}(s:Finset ι)(P:ι→Plane→ℝ)(p:ι→ℝ)
    {C v A H:ℝ}{N:ℕ}(hp:∀i ∈ s,0 ≤ p i)
    (hP:∀i ∈ s,weightComparable (P i) C v A H N):
    weightComparable (fun z=>∑i ∈ s,p i*P i z) C v A H N:=by
  intro x y
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ p i*((1+C*shearDistance v A (y-x)/H)^N*P i x):=mul_le_mul_of_nonneg_left (hP i hi x y) (hp i hi)
    _ = _:=by ring

theorem comparable_cap {P:Plane→ℝ}{C v A H:ℝ}{N:ℕ}
    (hC:0 ≤ C)(hA:0 < A)(hH:0 < H)(hP:weightComparable P C v A H N)
    {cap:ℝ}(hc:0 ≤ cap):
    weightComparable (fun z=>min (P z) cap) C v A H N:=by
  intro x y
  let K:ℝ:=(1+C*shearDistance v A (y-x)/H)^N
  have hK:1 ≤ K:=physicalWeightFactor_one_le hC hA hH N _
  change min (P y) cap ≤ K*min (P x) cap
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hK)]
  apply le_min
  · exact (min_le_left _ _).trans (hP x y)
  · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hK hc])

end
end R532.Decoupling
