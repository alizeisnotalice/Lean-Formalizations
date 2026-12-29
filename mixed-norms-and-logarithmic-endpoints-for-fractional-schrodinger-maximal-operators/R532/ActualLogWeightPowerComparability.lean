module
public import R532.ActualFractionalUniformTime

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualJapanese_monotoneOn:MonotoneOn actualJapanese (Ici 0):=by
  intro x hx y hy hxy
  unfold actualJapanese
  apply Real.sqrt_le_sqrt
  nlinarith only [mul_nonneg (show 0≤x+y by linarith [show 0≤x from hx,show 0≤y from hy]) (sub_nonneg.mpr hxy)]

theorem actualJapanese_linear_upper {x:ℝ}(hx:0≤x):actualJapanese x≤1+x:=by
  unfold actualJapanese
  apply (Real.sqrt_le_iff).2
  constructor <;> nlinarith

theorem actualLogLevel_monotoneOn (j:ℕ):MonotoneOn (actualLogLevel j) (Ici 0):=by
  induction j with
  | zero=>exact actualJapanese_monotoneOn
  | succ j ih=>
    intro x hx y hy hxy
    change actualLogStep (actualLogLevel j x)≤actualLogStep (actualLogLevel j y)
    unfold actualLogStep
    exact Real.log_le_log (add_pos (Real.exp_pos _) (actualLogLevel_pos j x))
      (add_le_add_right (ih hx hy hxy) _)

theorem actualLogLevel_one_ge_log {N:ℝ}(hN:1≤N):
    Real.log N≤actualLogLevel 1 N:=by
  change Real.log N≤Real.log (Real.exp 1+actualJapanese N)
  exact Real.log_le_log (zero_lt_one.trans_le hN) (by linarith [(le_abs_self N).trans (actualJapanese_abs_le N),Real.exp_pos (1:ℝ)])

theorem actualLogStep_compare {a b K:ℝ}(ha:1≤a)(hb:b≤K*a)(hK:1≤K)(hb0:1≤b):
    actualLogStep b≤(1+Real.log K)*actualLogStep a:=by
  have hA:0<a:=zero_lt_one.trans_le ha
  have hK0:0<K:=zero_lt_one.trans_le hK
  have h0:Real.exp 1+b≤K*(Real.exp 1+a):=by
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hK) (Real.exp_pos (1:ℝ)).le]
  calc
    _ ≤ Real.log (K*(Real.exp 1+a)):=Real.log_le_log (add_pos (Real.exp_pos _) (zero_lt_one.trans_le hb0)) h0
    _ = Real.log K+actualLogStep a:=by rw [Real.log_mul hK0.ne' (add_pos (Real.exp_pos _) hA).ne'];rfl
    _ ≤ _:=by nlinarith only [mul_nonneg (Real.log_nonneg hK) (sub_nonneg.mpr (actualLogStep_ge_one hA.le))]

def actualLogLevelPowerConst (C p:ℝ)(j:ℕ):ℝ:=
  Nat.rec (Real.log (Real.exp 1+1+C)+p) (fun _ a=>1+Real.log a) j

theorem actualLogLevelPowerConst_ge_one {C p:ℝ}(hC:1≤C)(hp:1≤p)(j:ℕ):
    1≤actualLogLevelPowerConst C p j:=by
  induction j with
  | zero=>
    change 1≤Real.log (Real.exp 1+1+C)+p
    linarith [Real.log_nonneg (show 1≤Real.exp 1+1+C by linarith [Real.exp_pos (1:ℝ)])]
  | succ j ih=>change 1≤1+Real.log (actualLogLevelPowerConst C p j);linarith [Real.log_nonneg ih]

theorem actualLogLevel_power_compare {C p N y:ℝ}(hC:1≤C)(hp:1≤p)(hN:1≤N)(hY:N≤y)(hY':y≤C*N^p)(j:ℕ):
    actualLogLevel (j+1) y≤actualLogLevelPowerConst C p j*actualLogLevel (j+1) N:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hy0:0<y:=hN0.trans_le hY
  have hP:1≤N^p:=Real.one_le_rpow hN (zero_le_one.trans hp)
  induction j with
  | zero=>
    have H:Real.exp 1+actualJapanese y≤(Real.exp 1+1+C)*N^p:=by
      have hJ:=actualJapanese_linear_upper hy0.le
      linarith only [hJ,hY',mul_nonneg (show 0≤Real.exp 1+1 by positivity) (sub_nonneg.mpr hP)]
    change Real.log (Real.exp 1+actualJapanese y)≤(Real.log (Real.exp 1+1+C)+p)*actualLogLevel 1 N
    calc
      _ ≤ Real.log ((Real.exp 1+1+C)*N^p):=Real.log_le_log
        (add_pos (Real.exp_pos _) (zero_lt_one.trans_le (actualJapanese_ge_one y))) H
      _ = Real.log (Real.exp 1+1+C)+p*Real.log N:=by
        rw [Real.log_mul (show Real.exp 1+1+C≠0 by positivity) (Real.rpow_pos_of_pos hN0 _).ne',Real.log_rpow hN0]
      _ ≤ _:=by
        have hl:=actualLogLevel_one_ge_log hN
        have hL:=actualLogLevel_ge_one 1 N
        have hC':0≤Real.log (Real.exp 1+1+C):=Real.log_nonneg (by linarith [Real.exp_pos (1:ℝ)])
        nlinarith only [mul_nonneg hC' (sub_nonneg.mpr hL),mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr hl)]
  | succ j ih=>
    exact actualLogStep_compare (actualLogLevel_ge_one (j+1) N) ih
      (actualLogLevelPowerConst_ge_one hC hp j) (actualLogLevel_ge_one (j+1) y)

theorem actualLogLevel_ratio_rpow_bound {a b K q:ℝ}(ha:0<a)(hab:a≤b)(hK:1≤K)(hb:b≤K*a):
    (a/b)^q≤K^|q|:=by
  have hb0:0<b:=ha.trans_le hab
  have hK0:0<K:=zero_lt_one.trans_le hK
  by_cases hq:0≤q
  · have H:a/b≤1:=(div_le_one hb0).2 hab
    exact (Real.rpow_le_one (div_nonneg ha.le hb0.le) H hq).trans (Real.one_le_rpow hK (abs_nonneg _))
  · have hq':q≤0:=(le_of_not_ge hq)
    have H:1/K≤a/b:=(div_le_div_iff₀ hK0 hb0).2 (by linarith only [hb])
    have HH:=Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hK0) H hq'
    rw [one_div,←Real.rpow_neg_eq_inv_rpow] at HH
    simpa only [abs_of_nonpos hq'] using HH

/-- Exact logarithmic weight comparability on polynomial-size frequency
ranges, with no epsilon loss in the principal kernel exponent. -/
theorem actualLogWeight_power_compare {C p:ℝ}(hC:1≤C)(hp:1≤p)(γ κ τ:ℝ):
    ∃A:ℝ,0<A∧∀N y:ℝ,1≤N→N≤y→y≤C*N^p→
      actualLogWeight γ κ τ N/actualLogWeight γ κ τ y≤A:=by
  let K:=actualLogLevelPowerConst C p
  have hK(j:ℕ):1≤K j:=actualLogLevelPowerConst_ge_one hC hp j
  let A:=(K 0)^|γ| *(K 1)^|κ| *(K 2)^|τ|
  have hk0:∀j,0<K j:=fun j=>zero_lt_one.trans_le (hK j)
  refine ⟨A,mul_pos (mul_pos (Real.rpow_pos_of_pos (hk0 0) _) (Real.rpow_pos_of_pos (hk0 1) _)) (Real.rpow_pos_of_pos (hk0 2) _),fun N y hN hNy hy=>?_⟩
  have H(j:ℕ)(q:ℝ):(actualLogLevel (j+1) N/actualLogLevel (j+1) y)^q≤(K j)^|q|:=
    actualLogLevel_ratio_rpow_bound (actualLogLevel_pos _ _)
      (actualLogLevel_monotoneOn _ (zero_le_one.trans hN) (zero_le_one.trans (hN.trans hNy)) hNy)
      (hK j) (actualLogLevel_power_compare hC hp hN hNy hy j)
  have h0:=H 0 γ
  have h1:=H 1 κ
  have h2:=H 2 τ
  have HE: actualLogWeight γ κ τ N/actualLogWeight γ κ τ y=
      (actualLogLevel 1 N/actualLogLevel 1 y)^γ*
      (actualLogLevel 2 N/actualLogLevel 2 y)^κ*
      (actualLogLevel 3 N/actualLogLevel 3 y)^τ:=by
    unfold actualLogWeight
    simp only [Real.div_rpow (actualLogLevel_pos 1 _).le (actualLogLevel_pos 1 _).le,
      Real.div_rpow (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le,
      Real.div_rpow (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le]
    ring
  rw [HE]
  exact mul_le_mul (mul_le_mul h0 h1 (Real.rpow_nonneg (div_nonneg (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le) _)
    (Real.rpow_nonneg (zero_le_one.trans (hK 0)) _)) h2
    (Real.rpow_nonneg (div_nonneg (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le) _)
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hK 0)) _) (Real.rpow_nonneg (zero_le_one.trans (hK 1)) _))

end
end R532
