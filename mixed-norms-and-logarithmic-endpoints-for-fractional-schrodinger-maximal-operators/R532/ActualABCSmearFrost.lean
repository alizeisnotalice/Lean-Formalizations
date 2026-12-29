module
public import R532.ActualABCSmear

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem abcSmear_ball_nc_bound {ι:Type*}{d t A:ℝ}(hd:0<d)(hA:0≤A)
    (S:Finset ι)(hS:S.Nonempty)(f:ι→ℝ)(hNC:abcSlopeNC d t A S f)
    (y r R:ℝ)(hR:r+d/4≤R)(hdR:d≤R){M:ℝ}(hM:0≤M)
    (hCell:∀i∈S,abcCell d (f i) (Icc (y-r) (y+r))≤ENNReal.ofReal M):
    abcSmear d S f (Icc (y-r) (y+r))≤ENNReal.ofReal (A*R^t*M):=by
  let F:=S.filter (fun i=>|f i-y|≤R)
  have h:=abcSmear_ball_count hd S f y r hR (ENNReal.ofReal M) hCell
  have hc:(0:ℝ)<S.card:=by exact_mod_cast hS.card_pos
  have hN:(F.card:ℝ)/(S.card:ℝ)≤A*R^t:=
    (div_le_iff₀ hc).2 (hNC y R hdR)
  have hU:ENNReal.ofReal ((F.card:ℝ)/(S.card:ℝ)*M)≤ENNReal.ofReal (A*R^t*M):=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hM)
  have hEq:(S.card:ℝ≥0∞)⁻¹*(F.card:ℝ≥0∞)*ENNReal.ofReal M=
      ENNReal.ofReal ((F.card:ℝ)/(S.card:ℝ)*M):=by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos hc,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm (S.card:ℝ≥0∞)⁻¹]
  exact h.trans (hEq.trans_le hU)

/-- All-scale genuine one-dimensional Frostman law from the discrete
all-r≥d condition. Small scales use true interval lengths, not atoms. -/
theorem abcSmear_frostman {ι:Type*}{d t A:ℝ}(hd:0<d)(ht:0≤t)(ht1:t≤1)(hA:0≤A)
    (S:Finset ι)(hS:S.Nonempty)(f:ι→ℝ)(hNC:abcSlopeNC d t A S f)
    (y r:ℝ)(hr:0<r):
    abcSmear d S f (Icc (y-r) (y+r))≤ENNReal.ofReal (4*A*r^t):=by
  by_cases hSmall:2*r≤d
  · have hCell:∀i∈S,abcCell d (f i) (Icc (y-r) (y+r))≤ENNReal.ofReal (4*r/d):=by
      intro i hi
      have h:=abcCell_ball_small hd (f i) y r
      refine h.trans_eq ?_
      rw [show 4*r/d=(2*r)/(d/2) by ring,ENNReal.ofReal_div_of_pos (by positivity : 0<d/2),mul_comm]
      rfl
    have h:=abcSmear_ball_nc_bound hd hA S hS f hNC y r d (by linarith) le_rfl
      (by positivity : 0≤4*r/d) hCell
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hrd:0≤r/d:=by positivity
    have hrd1:r/d≤1:=(div_le_iff₀ hd).2 (by linarith)
    have hpow:r/d≤(r/d)^t:=by
      nth_rw 1 [←Real.rpow_one (r/d)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hrd1 ht1
    have hmul:=mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd.le t)
    rw [Real.div_rpow hr.le hd.le] at hmul
    have he:d^t*(r^t/d^t)=r^t:=by field_simp [Real.rpow_pos_of_pos hd t |>.ne']
    rw [he] at hmul
    calc
      A*d^t*(4*r/d) = 4*A*(d^t*(r/d)):=by ring
      _≤4*A*r^t:=mul_le_mul_of_nonneg_left hmul (by positivity)
  · have hCell:∀i∈S,abcCell d (f i) (Icc (y-r) (y+r))≤ENNReal.ofReal 1:=by
      intro i hi
      have hp := abcCell_probability hd (f i)
      rw [ENNReal.ofReal_one,←hp.measure_univ]
      exact measure_mono (Set.subset_univ _)
    have h:=abcSmear_ball_nc_bound hd hA S hS f hNC y r (2*r) (by linarith) (le_of_not_ge hSmall)
      (show 0≤(1:ℝ) by norm_num) hCell
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one,Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hr.le]
    have hp:(2:ℝ)^t≤2:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) ht1
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA) (Real.rpow_nonneg hr.le t),
      mul_nonneg hA (Real.rpow_nonneg hr.le t)]

end
end R532.OS29
