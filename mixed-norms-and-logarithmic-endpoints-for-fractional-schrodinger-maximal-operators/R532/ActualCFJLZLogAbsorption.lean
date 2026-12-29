module
public import R532.ActualCFJLZLemma25Budget

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory Asymptotics
open scoped Classical BigOperators ENNReal NNReal

theorem eventual_log_power_lt_rpow (C r ε:ℝ)(hε:0<ε):
    ∀ᶠH:ℝ in atTop,C*(Real.log H)^r<H^ε :=by
  let c:ℝ:=1/(2*(|C|+1))
  have hc:0<c:=by positivity
  have h:= (isLittleO_log_rpow_rpow_atTop r hε).bound hc
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with H hH hHlarge
  have hH0:0<H:=(Real.exp_pos _).trans_le hHlarge
  have hLog:1 ≤ Real.log H:=by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hHlarge
  have hp:0 ≤ (Real.log H)^r:=Real.rpow_nonneg (by linarith) _
  have hR:0<H^ε:=Real.rpow_pos_of_pos hH0 _
  have hB:(Real.log H)^r ≤ c*H^ε:=by simpa only [Real.norm_of_nonneg hp,Real.norm_of_nonneg hR.le] using hH
  have hC:|C| *c<1:=by
    unfold c
    rw [mul_one_div,div_lt_iff₀ (show 0<2*(|C|+1) by positivity)]
    linarith [abs_nonneg C]
  calc
    _ ≤ |C| *(Real.log H)^r:=mul_le_mul_of_nonneg_right (le_abs_self _) hp
    _ ≤ |C| *(c*H^ε):=mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _=(|C| *c)*H^ε:=by ring
    _<1*H^ε:=mul_lt_mul_of_pos_right hC hR
    _=_:=one_mul _

theorem exists_dyadic_depth_log (x:ℝ)(hx:2 ≤ x):
    ∃J:ℕ,0<J ∧ x<(2:ℝ)^J ∧ (J:ℝ) ≤ 1+Real.log x/Real.log 2 :=by
  obtain ⟨n,hn,hnext⟩:=exists_selection_depth x hx 2 (by norm_num)
  refine ⟨n+1,by omega,hnext,?_⟩
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have H:=Real.log_le_log (show 0<(2:ℝ)^n by positivity) hn
  rw [Real.log_pow] at H
  have hn':(n:ℝ) ≤ Real.log x/Real.log 2:=(le_div_iff₀ hlog).mpr H
  push_cast
  linarith

/-- The actual dyadic class counts grow at most log H. -/
theorem heavy_dyadic_counts (P H:ℝ)(hP:0 ≤ P)(hH:Real.exp 1 ≤ H):
    ∃J N:ℕ,0<J ∧ 0<N ∧
      P+1 < H^(-10:ℝ)*2^J ∧ 4*H < (2:ℝ)^N ∧
      (J:ℝ)  ≤  (1+Real.log (2*(P+1))/Real.log 2+10/Real.log 2)*Real.log H ∧
      (N:ℝ)  ≤  (1+Real.log 4/Real.log 2+1/Real.log 2)*Real.log H :=by
  have hH0:0<H:=(Real.exp_pos _).trans_le hH
  have hLog:1 ≤ Real.log H:=by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hH
  have hHone:1 ≤ H:=by
    have h:=Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
    exact h.trans hH
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  let X:=2*(P+1)*H^(10:ℕ)
  have hX:2 ≤ X:=by
    have hPow:1 ≤ H^(10:ℕ):=one_le_pow₀ hHone
    unfold X
    nlinarith only [mul_le_mul_of_nonneg_left hPow (show 0 ≤ 2*(P+1) by positivity),hP]
  obtain ⟨J,hJ,hJx,hJlog⟩:=exists_dyadic_depth_log X hX
  obtain ⟨N,hN,hNx,hNlog⟩:=exists_dyadic_depth_log (4*H) (by linarith)
  refine ⟨J,N,hJ,hN,?_,hNx,?_,?_⟩
  · rw [Real.rpow_neg hH0.le,show H^(10:ℝ)=H^(10:ℕ) by norm_num]
    have hp:0<H^(10:ℕ):=pow_pos hH0 _
    rw [inv_mul_eq_div,lt_div_iff₀ hp]
    unfold X at hJx
    have hpp:0 ≤ (P+1)*H^(10:ℕ):=by positivity
    linarith only [hJx,hpp]
  · unfold X at hJlog
    rw [Real.log_mul (by positivity : (2*(P+1):ℝ)≠0) (pow_pos hH0 10).ne',Real.log_pow] at hJlog
    have hconst:0 ≤ Real.log (2*(P+1))/Real.log 2:=div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    apply hJlog.trans
    rw [add_div]
    calc
      _=1+Real.log (2*(P+1))/Real.log 2+(10/Real.log 2)*Real.log H:=by ring
      _ ≤ (1+Real.log (2*(P+1))/Real.log 2)*Real.log H+(10/Real.log 2)*Real.log H:=by
        have h:=mul_le_mul_of_nonneg_left hLog (show 0 ≤ 1+Real.log (2*(P+1))/Real.log 2 by linarith)
        linarith only [h]
      _=_:=by ring
  · rw [Real.log_mul (by norm_num) hH0.ne'] at hNlog
    have hconst:0 ≤ Real.log 4/Real.log 2:=div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le
    apply hNlog.trans
    rw [add_div]
    calc
      _=1+Real.log 4/Real.log 2+(1/Real.log 2)*Real.log H:=by ring
      _ ≤ (1+Real.log 4/Real.log 2)*Real.log H+(1/Real.log 2)*Real.log H:=by
        have h:=mul_le_mul_of_nonneg_left hLog (show 0 ≤ 1+Real.log 4/Real.log 2 by linarith)
        linarith only [h]
      _=_:=by ring

theorem logK_from_H (K H L b:ℝ)(hK:2 ≤ K)(hH:Real.exp 1 ≤ H)(hL:1 ≤ L)(hb:0<b)
    (hcomp:K^b ≤ L*H):
    Real.log (2*K)  ≤  (Real.log 2+(Real.log L+1)/b)*Real.log H :=by
  have hK0:0<K:=by linarith
  have hH0:0<H:=(Real.exp_pos _).trans_le hH
  have hL0:0<L:=by linarith
  have hLog:1 ≤ Real.log H:=by
    rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hH
  have hLogL:0 ≤ Real.log L:=Real.log_nonneg hL
  have h:=Real.log_le_log (Real.rpow_pos_of_pos hK0 b) hcomp
  rw [Real.log_rpow hK0,Real.log_mul hL0.ne' hH0.ne'] at h
  have h':Real.log K ≤ (Real.log L+1)/b*Real.log H:=by
    have h1:Real.log K ≤ (Real.log L+Real.log H)/b:=(le_div_iff₀ hb).mpr (by linarith only [h,show Real.log K*b=b*Real.log K by ring])
    apply h1.trans
    rw [div_eq_mul_inv,show (Real.log L+1)/b*Real.log H=((Real.log L+1)*Real.log H)*b⁻¹ by ring]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb.le)
    have h2:=mul_le_mul_of_nonneg_left hLog hLogL
    linarith only [h2,show (Real.log L+1)*Real.log H=Real.log L*Real.log H+Real.log H by ring]
  rw [Real.log_mul (by norm_num) hK0.ne']
  have h2:Real.log 2 ≤ Real.log 2*Real.log H:=by
    simpa using mul_le_mul_of_nonneg_left hLog (Real.log_nonneg (by norm_num))
  linarith only [h',h2,show (Real.log 2+(Real.log L+1)/b)*Real.log H=Real.log 2*Real.log H+((Real.log L+1)/b)*Real.log H by ring]

end R532.CFJLZSelection
