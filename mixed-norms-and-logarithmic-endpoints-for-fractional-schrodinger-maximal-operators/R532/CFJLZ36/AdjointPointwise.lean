module
public import R532.CFJLZ36.KernelIntegral

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem annulusAdj_far_from_kernel {α s σ C K:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hC:0<C)(hK:1≤K)
    {N R:ℝ}(hN:1≤N)(hR:1≤R)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)
    {B:ℝ}(hB:0≤B)(hb:∀x,‖g x‖≤B)
    (hTime:∀y,g y≠0→N^α*|T y|≤R)
    (hKernel:∀t z,N^α*|t|≤R→K*R/N≤ |z|→‖annulusKernel α s N t z‖≤C*N^(-1-s)/|z|^2)
    {F:Set ℝ}(hF:MeasurableSet F)(x:ℝ)(hFar:∀y∈F,K*R/N≤dist y x):
    ‖annulusAdj α s σ N T (F.indicator g) x‖≤
        (16*C/K)*N^(-σ)/R*truncatedMax (fun y=>‖g y‖) (R/N) x:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hK0:0<K:=zero_lt_one.trans_le hK
  let r:=R/N
  let d:=K*R/N
  have hr:0<r:=div_pos hR0 hN0
  have hd:0<d:=div_pos (mul_pos hK0 hR0) hN0
  have hrd:r≤d:=div_le_div_of_nonneg_right (le_mul_of_one_le_left hR0.le hK) hN0.le
  let b:=truncatedMax (fun y=>‖g y‖) r x
  have hb0:0≤b:=ENNReal.toReal_nonneg
  have hPt:=annulusAdj_lintegral hα hα1 hs σ hN hT (hg.indicator hF) (hI.indicator hF) x
  let A:=ENNReal.ofReal (C*N^(-1-s))
  have hUpper:(∫⁻y,ENNReal.ofReal ‖annulusKernel α s N (-T y) (x-y)‖*
       ENNReal.ofReal ‖F.indicator g y‖)≤
       A*(∫⁻y in {y|d≤dist y x},ENNReal.ofReal ((dist y x)⁻¹^2)*ENNReal.ofReal ‖g y‖):=by
    have hS:MeasurableSet {y|d≤dist y x}:=measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable
    have hm:Measurable (fun y:ℝ=>ENNReal.ofReal ((dist y x)⁻¹^2)*ENNReal.ofReal ‖g y‖):=
      (((continuous_id.dist continuous_const).measurable.inv.pow_const (2:ℕ)).ennreal_ofReal).mul hg.norm.ennreal_ofReal
    rw [←lintegral_indicator hS,←lintegral_const_mul _ (hm.indicator hS)]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy:y∈F
    · have hD:d≤dist y x:=hFar y hy
      rw [indicator_of_mem hy,indicator_of_mem (show y∈{y|d≤dist y x} from hD)]
      by_cases hz:g y=0
      · simp [hz]
      · have H:=hKernel (-T y) (x-y) (by rw [abs_neg];exact hTime y hz)
          (by rw [abs_sub_comm,←Real.dist_eq];exact hD)
        rw [abs_sub_comm,←Real.dist_eq,div_eq_mul_inv,←inv_pow] at H
        have he:A*ENNReal.ofReal ((dist y x)⁻¹^2)=ENNReal.ofReal (C*N^(-1-s)*(dist y x)⁻¹^2):=by
          dsimp [A];exact (ENNReal.ofReal_mul (by positivity:0≤C*N^(-1-s))).symm
        rw [←mul_assoc,he]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal H) _
    · rw [indicator_of_notMem hy,norm_zero,ENNReal.ofReal_zero,mul_zero]
      exact zero_le
  have hBall:=inverseSquare_tail_ball hg.norm (fun _=>norm_nonneg _) hB hb hr hrd x
  have HH:=hPt.trans (mul_le_mul_right (hUpper.trans (mul_le_mul_right hBall _)) _)
  have hE:ENNReal.ofReal (N^(s-σ))* (A*ENNReal.ofReal (16*b/d))=
     ENNReal.ofReal ((16*C/K)*N^(-σ)/R*b):=by
    dsimp [A]
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show N^(s-σ)*(C*N^(-1-s)*(16*b/d))=C*(N^(s-σ)*N^(-1-s))*(16*b/d) by ring,
      ←Real.rpow_add hN0,show s-σ+(-1-s)= -1-σ by ring,show -1-σ= -σ-1 by ring,Real.rpow_sub hN0,Real.rpow_one]
    dsimp[d]
    field_simp
  rw [hE] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HH

theorem annulusAdj_near_from_kernel {α s σ C K:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hC:0<C)(hK:1≤K)
    {N R Q:ℝ}(hN:1≤N)(hR:1≤R)(hQ:0≤Q)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)
    {B:ℝ}(hB:0≤B)(hb:∀x,‖g x‖≤B)
    (hKernel:∀y,g y≠0→∀z,‖annulusKernel α s N (-T y) z‖≤Q*N^(1-s))(x:ℝ):
    ‖annulusAdj α s σ N T ((ball x (K*R/N)).indicator g) x‖≤
       4*K*Q*N^(-σ)*R*truncatedMax (fun y=>‖g y‖) (R/N) x:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hK0:0<K:=zero_lt_one.trans_le hK
  let r:=R/N
  let d:=K*R/N
  have hr:0<r:=div_pos hR0 hN0
  have hd:0<d:=div_pos (mul_pos hK0 hR0) hN0
  have hrd:r≤d:=div_le_div_of_nonneg_right (le_mul_of_one_le_left hR0.le hK) hN0.le
  let b:=truncatedMax (fun y=>‖g y‖) r x
  have hb0:0≤b:=ENNReal.toReal_nonneg
  have hBallSet:MeasurableSet (ball x d):=measurableSet_ball
  have hPt:=annulusAdj_lintegral hα hα1 hs σ hN hT (hg.indicator hBallSet)
    (hI.indicator hBallSet) x
  let A:=ENNReal.ofReal (Q*N^(1-s))
  have hUpper:(∫⁻y,ENNReal.ofReal ‖annulusKernel α s N (-T y) (x-y)‖*
        ENNReal.ofReal ‖(ball x d).indicator g y‖)≤A*ballMass (fun y=>‖g y‖) x d:=by
    unfold ballMass
    rw [←lintegral_indicator hBallSet,←lintegral_const_mul _ (hg.norm.ennreal_ofReal.indicator hBallSet)]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy:y∈ball x d
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      by_cases hz:g y=0
      · simp [hz]
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hKernel y hz (x-y))) _
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,norm_zero,ENNReal.ofReal_zero,mul_zero,mul_zero]
  have hBall:=truncatedMax_ball_bound hg.norm (fun _=>norm_nonneg _) hB hb hr hrd x
  have HH:=hPt.trans (mul_le_mul_right (hUpper.trans (mul_le_mul_right hBall _)) _)
  have hE:ENNReal.ofReal (N^(s-σ))*(A*ENNReal.ofReal (4*d*b))=
      ENNReal.ofReal (4*K*Q*N^(-σ)*R*b):=by
    dsimp [A]
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show N^(s-σ)*(Q*N^(1-s)*(4*d*b))=Q*(N^(s-σ)*N^(1-s))*(4*d*b) by ring,
       ←Real.rpow_add hN0,show s-σ+(1-s)= -σ+1 by ring,Real.rpow_add hN0,Real.rpow_one]
    dsimp[d]
    field_simp
  rw [hE] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HH

end
end R532.CFJLZ36
