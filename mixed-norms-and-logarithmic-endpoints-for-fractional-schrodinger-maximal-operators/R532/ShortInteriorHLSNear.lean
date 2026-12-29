module
public import R532.ShortInteriorHLSMax

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorFractionalKernel (D x:ℝ):ℝ≥0∞:=ENNReal.ofReal (|x|^(D-1))

theorem shortInteriorFractionalKernel_measurable (D:ℝ):Measurable (shortInteriorFractionalKernel D):=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)

def shortInteriorNearRadius (R:ℝ)(k:ℕ):ℝ:=R*(1/2:ℝ)^k

theorem shortInteriorNearRadius_pos {R:ℝ}(hR:0<R)(k:ℕ):0<shortInteriorNearRadius R k:=by unfold shortInteriorNearRadius;positivity

theorem shortInteriorNearRadius_tendsto (R:ℝ):Tendsto (shortInteriorNearRadius R) atTop (𝓝 0):=by
  unfold shortInteriorNearRadius
  simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).const_mul R)

theorem shortInteriorNearKernel_dyadic {D R:ℝ}(hD:0<D)(hD1:D<1)(hR:0<R)(x y:ℝ):
    (ball x R).indicator (fun y=>shortInteriorFractionalKernel D (x-y)) y≤
    ∑'k:ℕ,(ball x (shortInteriorNearRadius R k)).indicator
      (fun _=>ENNReal.ofReal ((shortInteriorNearRadius R k/2)^(D-1))) y:=by
  by_cases h:y∈ball x R
  · rw [indicator_of_mem h]
    by_cases hy:x=y
    · subst y;unfold shortInteriorFractionalKernel;rw [sub_self,abs_zero,Real.zero_rpow (by linarith:D-1≠0),ENNReal.ofReal_zero];exact zero_le
    have hdist:0<dist y x:=dist_pos.mpr (Ne.symm hy)
    have hEx:∃k:ℕ,shortInteriorNearRadius R k≤dist y x:=by
      obtain ⟨k,hk⟩:=eventually_atTop.mp ((shortInteriorNearRadius_tendsto R).eventually (Iio_mem_nhds hdist))
      exact ⟨k,(hk k le_rfl).le⟩
    let k:=Nat.find hEx
    have hk:shortInteriorNearRadius R k≤dist y x:=Nat.find_spec hEx
    have hk0:k≠0:=by intro h0;rw [h0,shortInteriorNearRadius,pow_zero,mul_one] at hk; exact (not_le_of_gt h) hk
    let j:=k-1
    have hj:j<k:=by unfold j;omega
    have hJ:dist y x<shortInteriorNearRadius R j:=lt_of_not_ge (Nat.find_min hEx hj)
    have hE:shortInteriorNearRadius R k=shortInteriorNearRadius R j/2:=by rw [show k=j+1 by unfold j;omega,shortInteriorNearRadius,pow_succ];unfold shortInteriorNearRadius;ring
    have hBound:shortInteriorFractionalKernel D (x-y)≤ENNReal.ofReal ((shortInteriorNearRadius R j/2)^(D-1)):=by
      unfold shortInteriorFractionalKernel
      rw [←Real.dist_eq,dist_comm x y,←hE]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (shortInteriorNearRadius_pos hR k) hk (by linarith))
    refine hBound.trans ?_
    have H:=ENNReal.le_tsum (f:=fun k:ℕ=>(ball x (shortInteriorNearRadius R k)).indicator (fun _=>ENNReal.ofReal ((shortInteriorNearRadius R k/2)^(D-1))) y) j
    rwa [indicator_of_mem (show y∈ball x (shortInteriorNearRadius R j) from hJ)] at H
  · rw [indicator_of_notMem h];exact zero_le

theorem shortInteriorNearKernel_bound {D R:ℝ}(hD:0<D)(hD1:D<1)(hR:0<R)
    (g:ℝ→ℝ)(hg:Measurable g)(hn:∀x,0≤g x){B:ℝ}(hB:0≤B)(hBound:∀x,g x≤B)(x:ℝ):
    (∫⁻y in ball x R,shortInteriorFractionalKernel D (x-y)*ENNReal.ofReal (g y))≤
      ENNReal.ofReal (2*(1/2:ℝ)^(D-1)/(1-(1/2:ℝ)^D)*R^D*shortInteriorCenteredMax g x):=by
  have hMnon:0 ≤ shortInteriorCenteredMax g x:=ENNReal.toReal_nonneg
  let a:ℝ:=(1/2:ℝ)^D
  have ha:0<a:=by positivity
  have ha1:a<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hD
  let F:=fun k:ℕ=>fun y:ℝ=>(ball x (shortInteriorNearRadius R k)).indicator (fun _=>ENNReal.ofReal ((shortInteriorNearRadius R k/2)^(D-1))) y*ENNReal.ofReal (g y)
  have hF:∀k,Measurable (F k):=fun k=>(measurable_const.indicator measurableSet_ball).mul (ENNReal.measurable_ofReal.comp hg)
  rw [←lintegral_indicator measurableSet_ball]
  have H:∀y:ℝ,(ball x R).indicator (fun y=>shortInteriorFractionalKernel D (x-y)*ENNReal.ofReal (g y)) y≤∑'k,F k y:=by
    intro y
    have hE:(ball x R).indicator (fun y=>shortInteriorFractionalKernel D (x-y)*ENNReal.ofReal (g y)) y=(ball x R).indicator (fun y=>shortInteriorFractionalKernel D (x-y)) y*ENNReal.ofReal (g y):=by by_cases hh:y∈ball x R <;> simp [hh]
    rw [hE,show (∑'k,F k y)=(∑'k,(ball x (shortInteriorNearRadius R k)).indicator (fun _=>ENNReal.ofReal ((shortInteriorNearRadius R k/2)^(D-1))) y)*ENNReal.ofReal (g y) by unfold F;rw [ENNReal.tsum_mul_right]]
    exact mul_le_mul_left (shortInteriorNearKernel_dyadic hD hD1 hR x y) _
  refine (lintegral_mono H).trans ?_
  rw [lintegral_tsum (fun k=>(hF k).aemeasurable)]
  have hRow:∀k:ℕ,(∫⁻y,F k y)≤ENNReal.ofReal (2*(1/2:ℝ)^(D-1)*R^D*shortInteriorCenteredMax g x)*(ENNReal.ofReal a)^k:=by
    intro k
    let r:=shortInteriorNearRadius R k
    have hr:0<r:=shortInteriorNearRadius_pos hR _
    have hEq:F k=(ball x r).indicator (fun y=>ENNReal.ofReal ((r/2)^(D-1))*ENNReal.ofReal (g y)):=by funext y;by_cases hh:y∈ball x r <;> simp [F,r,hh]
    rw [hEq,lintegral_indicator measurableSet_ball]
    have hm:Measurable (fun y=>ENNReal.ofReal (g y)):=ENNReal.measurable_ofReal.comp hg
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul_right (shortInteriorCenteredMax_avg hg hn hB hBound x hr) _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_pow ha.le,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hP:(r/2)^(D-1)*r=(1/2:ℝ)^(D-1)*r^D:=by
      rw [div_eq_mul_inv,Real.mul_rpow hr.le (by norm_num)]
      calc
        _=(2⁻¹:ℝ)^(D-1)*(r^(D-1)*r^(1:ℝ)):=by rw [Real.rpow_one];ring
        _=_:=by rw [←Real.rpow_add hr];congr 2 <;> ring
    rw [show (r/2)^(D-1)*(2*r*shortInteriorCenteredMax g x)=2*((r/2)^(D-1)*r)*shortInteriorCenteredMax g x by ring,hP]
    unfold r shortInteriorNearRadius a
    rw [Real.mul_rpow hR.le (by positivity),←Real.rpow_natCast_mul (by norm_num:0≤(1/2:ℝ)),←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ)),mul_comm (k:ℝ) D]
    ring
  refine (ENNReal.tsum_le_tsum hRow).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub (p:=1) (q:=a) (by positivity),←ENNReal.ofReal_inv_of_pos (by linarith:0<1-a),←ENNReal.ofReal_mul (by positivity)]
  congr 1;unfold a;ring

end
end R532
