module
public import R532.ShortInteriorHLSNear

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorFarPower {R a:ℝ}(hR:0<R)(ha:a< -1)(x:ℝ):
    (∫⁻y in (ball x R)ᶜ,ENNReal.ofReal (|x-y|^a))≤ENNReal.ofReal (4*R^(a+1)/(1-2^(a+1))):=by
  let L:=fun k:ℕ=>R*(2:ℝ)^k
  let F:=fun k:ℕ=>fun y:ℝ=>(ball x (L (k+1))).indicator (fun _=>ENNReal.ofReal ((L k)^a)) y
  have hF:∀k,Measurable (F k):=fun k=>measurable_const.indicator measurableSet_ball
  have hL:∀k,0<L k:=by intro k;unfold L;positivity
  have hPoint:∀y:ℝ,((ball x R)ᶜ).indicator (fun y=>ENNReal.ofReal (|x-y|^a)) y≤∑'k,F k y:=by
    intro y
    by_cases hy:y∈ball x R
    · rw [indicator_of_notMem (by simpa using hy)];exact zero_le
    rw [indicator_of_mem (show y∈(ball x R)ᶜ from hy)]
    have hEx:∃k:ℕ,dist y x<L k:=by
      obtain ⟨k,hk⟩:=exists_nat_gt (dist y x/R)
      have H:(k:ℝ)<(2:ℝ)^k:=by exact_mod_cast Nat.lt_two_pow_self (n:=k)
      exact ⟨k,(div_lt_iff₀ hR).mp (hk.trans H) |>.trans_eq (by unfold L;ring)⟩
    let k:=Nat.find hEx
    have hk:dist y x<L k:=Nat.find_spec hEx
    have hk0:k≠0:=by intro h0;rw [h0,show L 0=R by simp [L]] at hk;exact hy hk
    let j:=k-1
    have hj:j<k:=by unfold j;omega
    have hJ:L j≤dist y x:=le_of_not_gt (Nat.find_min hEx hj)
    have hE:k=j+1:=by unfold j;omega
    have hBound:ENNReal.ofReal (|x-y|^a)≤ENNReal.ofReal ((L j)^a):=by
      rw [←Real.dist_eq,dist_comm x y]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hL j) hJ (by linarith))
    refine hBound.trans ?_
    have H:=ENNReal.le_tsum (f:=fun k=>F k y) j
    change (ball x (L (j+1))).indicator (fun _=>ENNReal.ofReal ((L j)^a)) y≤_ at H
    rw [indicator_of_mem (show y∈ball x (L (j+1)) from by rwa [←hE])] at H
    exact H
  rw [←lintegral_indicator measurableSet_ball.compl]
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_tsum (fun k=>(hF k).aemeasurable)]
  have hRow:∀k:ℕ,(∫⁻y,F k y)=ENNReal.ofReal (4*R^(a+1))*(ENNReal.ofReal ((2:ℝ)^(a+1)))^k:=by
    intro k
    unfold F
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const,Real.volume_ball,←ENNReal.ofReal_mul (by positivity [hL k]),←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    have he:L (k+1)=2*L k:=by unfold L;rw [pow_succ];ring
    rw [he]
    congr 1
    have hE:(L k)^a*L k=(L k)^(a+1):=by rw [Real.rpow_add (hL k),Real.rpow_one]
    rw [show (L k)^a*(2*(2*L k))=4*((L k)^a*L k) by ring,hE]
    unfold L
    rw [Real.mul_rpow hR.le (by positivity),←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul_natCast (by norm_num:0≤(2:ℝ)),mul_comm (k:ℝ) (a+1)]
    ring
  simp_rw [hRow]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,←ENNReal.ofReal_one,←ENNReal.ofReal_sub (p:=1) (q:=(2:ℝ)^(a+1)) (by positivity)]
  have hh:(2:ℝ)^(a+1)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [←ENNReal.ofReal_inv_of_pos (by linarith:0<1-(2:ℝ)^(a+1)),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf;rfl)

def shortInteriorFarConstant (D p:ℝ):ℝ:=(4/(1-2^((D-1)*(p/(p-1))+1)))^(1/(p/(p-1)))

theorem shortInteriorFarKernel_bound {D R p:ℝ}(hD:0<D)(hp:1<p)(hDp:D<1/p)(hR:0<R)
    (g:ℝ→ℝ)(hg:Measurable g)(hn:∀x,0≤g x)(x:ℝ):
    (∫⁻y in (ball x R)ᶜ,shortInteriorFractionalKernel D (x-y)*ENNReal.ofReal (g y))≤
      ENNReal.ofReal (shortInteriorFarConstant D p*R^(D-1/p))*(∫⁻y,ENNReal.ofReal (g y^p))^(1/p):=by
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hConj:Real.HolderConjugate q p:=by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hq,?_⟩
    unfold q;field_simp;ring
  have hA:(D-1)*q< -1:=by
    unfold q
    rw [←mul_div_assoc,div_lt_iff₀ (by linarith:0<p-1)]
    have H: D*p<1:=(lt_div_iff₀ (by linarith:0<p)).mp hDp
    nlinarith
  have hMeas:Measurable (fun y:ℝ=>shortInteriorFractionalKernel D (x-y)):=(shortInteriorFractionalKernel_measurable D).comp (by fun_prop)
  let ν:=volume.restrict (ball x R)ᶜ
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hConj hMeas.aemeasurable (ENNReal.measurable_ofReal.comp hg).aemeasurable
  have hF: (∫⁻y,shortInteriorFractionalKernel D (x-y)^q ∂ν)≤ENNReal.ofReal (4*R^((D-1)*q+1)/(1-2^((D-1)*q+1))):=by
    unfold shortInteriorFractionalKernel ν
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith:0≤q),←Real.rpow_mul (abs_nonneg _)]
    exact shortInteriorFarPower hR hA x
  have hG:(∫⁻y,(ENNReal.ofReal (g y))^p∂ν)≤∫⁻y,ENNReal.ofReal (g y^p):=by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hn _) (by linarith:0≤p)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine H.trans (mul_le_mul' (ENNReal.rpow_le_rpow hF (by positivity)) (ENNReal.rpow_le_rpow hG (by positivity))) |>.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity [show 0<1-(2:ℝ)^((D-1)*q+1) by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num:1<(2:ℝ)) (show (D-1)*q+1<0 by linarith)]]) (by positivity)]
  congr 2
  unfold shortInteriorFarConstant
  have he:4*R^((D-1)*q+1)/(1-2^((D-1)*q+1))=(4/(1-2^((D-1)*q+1)))*R^((D-1)*q+1):=by ring
  rw [he,Real.mul_rpow (by positivity [show 0<1-(2:ℝ)^((D-1)*q+1) by linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num:1<(2:ℝ)) (show (D-1)*q+1<0 by linarith)]]) (by positivity),←Real.rpow_mul hR.le]
  have hExp:((D-1)*q+1)*(1/q)=D-1/p:=by unfold q;field_simp;ring
  rw [hExp]

end
end R532
