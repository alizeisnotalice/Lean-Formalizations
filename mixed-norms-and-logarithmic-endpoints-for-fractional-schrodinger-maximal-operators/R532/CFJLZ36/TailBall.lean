module
public import R532.CFJLZ36.RadiusLevel

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def ballShell (x d:ℝ)(k:ℕ):Set ℝ:={y|2^k*d≤dist y x ∧ dist y x<2^(k+1)*d}

theorem ballShell_measurable (x d:ℝ)(k:ℕ):MeasurableSet (ballShell x d k):=
  (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable).inter
  (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)

theorem ballShell_cover (x:ℝ){d:ℝ}(hd:0<d):
    {y:ℝ|d≤dist y x}=⋃k:ℕ,ballShell x d k:=by
  ext y
  simp only [mem_setOf_eq,mem_iUnion]
  constructor
  · intro hy
    have hp:∃k:ℕ,dist y x<2^k*d:=by
      obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (dist y x/d) (show (1:ℝ)<2 by norm_num)
      exact ⟨k,(div_lt_iff₀ hd).mp hk⟩
    let k:=Nat.find hp
    have hk:dist y x<2^k*d:=Nat.find_spec hp
    have hk0:0<k:=by
      by_contra! h
      have h':k=0:=by omega
      rw [h',pow_zero,one_mul] at hk
      exact (not_lt_of_ge hy) hk
    refine ⟨k-1,?_⟩
    constructor
    · exact le_of_not_gt (Nat.find_min hp (by omega:k-1<k))
    · rwa [show k-1+1=k by omega]
  · rintro ⟨k,hk⟩
    exact (le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)))).trans hk.1

theorem inverseSquare_tail_ball {g:ℝ→ℝ}(hg:Measurable g)(hn:∀x,0≤g x)
    {B:ℝ}(hB:0≤B)(hb:∀x,g x≤B){r d:ℝ}(hr:0<r)(hrd:r≤d)(x:ℝ):
    (∫⁻y in {y|d≤dist y x},ENNReal.ofReal ((dist y x)⁻¹^2)*ENNReal.ofReal (g y))≤
      ENNReal.ofReal (16*truncatedMax g r x/d):=by
  have hd:0<d:=hr.trans_le hrd
  let b:=truncatedMax g r x
  have hb0:0≤b:=ENNReal.toReal_nonneg
  let F:=fun y=>ENNReal.ofReal ((dist y x)⁻¹^2)*ENNReal.ofReal (g y)
  have hF:Measurable F:=(((continuous_id.dist continuous_const).measurable.inv.pow_const (2:ℕ)).ennreal_ofReal).mul hg.ennreal_ofReal
  have hS (k:ℕ):(∫⁻y in ballShell x d k,F y)≤ENNReal.ofReal (8*b/d*((1/2:ℝ)^k)):=by
    let A:=2^k*d
    have hA:0<A:=by dsimp[A];positivity
    have hA2:0<2*A:=by positivity
    have hInc:ballShell x d k⊆ball x (2*A):=by
      intro y hy
      change dist y x<2*A
      have H:=hy.2
      dsimp [A]
      rwa [pow_succ,show (2:ℝ)^k*2*d=2*(2^k*d) by ring] at H
    have hPoint:(∫⁻y in ballShell x d k,F y)≤
        ∫⁻y in ballShell x d k,ENNReal.ofReal (A⁻¹^2)*ENNReal.ofReal (g y):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (ballShell_measurable x d k)] with y hy
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (inv_nonneg.mpr dist_nonneg) (inv_le_inv₀ (hA.trans_le hy.1) hA |>.2 hy.1) 2
    have hM:ballMass g x (2*A)≤ENNReal.ofReal (4*(2*A)*b):=
      truncatedMax_ball_bound hg hn hB hb hr
        (hrd.trans ((le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)) : 1≤(2:ℝ)^k)).trans (by linarith [hA.le] : A≤2*A))) x
    refine hPoint.trans ?_
    rw [lintegral_const_mul _ hg.ennreal_ofReal]
    refine (mul_le_mul_right (lintegral_mono_set (f:=fun y=>ENNReal.ofReal (g y)) hInc) _).trans ?_
    refine (mul_le_mul_right hM _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    dsimp [A]
    rw [div_eq_mul_inv,one_div,inv_pow]
    field_simp
    have hh:(2:ℝ)^k*(1/2:ℝ)^k=1:=by rw [←mul_pow];norm_num
    calc
      _=8*b:=by ring
      _=(2:ℝ)^k*b*8*(1/2:ℝ)^k:=by rw [show (2:ℝ)^k*b*8*(1/2:ℝ)^k=8*b*((2:ℝ)^k*(1/2:ℝ)^k) by ring,hh,mul_one]
  rw [ballShell_cover x hd]
  refine (lintegral_iUnion_le _ _).trans ?_
  refine (ENNReal.tsum_le_tsum hS).trans_eq ?_
  have hSum:Summable (fun k:ℕ=>8*b/d*((1/2:ℝ)^k)):=(summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_left _
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hSum,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)]
  congr 1;ring

end
end R532.CFJLZ36
