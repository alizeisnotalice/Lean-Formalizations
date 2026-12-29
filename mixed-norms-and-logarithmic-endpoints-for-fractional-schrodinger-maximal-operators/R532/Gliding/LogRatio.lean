module
public import R532.Gliding.Weights
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem glideJapanese_upper {x:ℝ}(hx:1≤x):actualJapanese x≤2*x:=by
  unfold actualJapanese
  apply (Real.sqrt_le_iff).mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg (x-1)]

theorem glideLogLevel_one_bounds {x:ℝ}(hx:1≤x):
    Real.log x≤actualLogLevel 1 x ∧ actualLogLevel 1 x≤Real.log x+Real.log (Real.exp 1+2):=by
  change Real.log x≤Real.log (Real.exp 1+actualJapanese x) ∧ _≤_
  have hPos:0<x:=zero_lt_one.trans_le hx
  constructor
  · exact Real.log_le_log hPos (by linarith [actualJapanese_abs_le x,abs_of_nonneg hPos.le,Real.exp_pos 1])
  · rw [← Real.log_mul (by positivity : x≠0) (by positivity : Real.exp 1+2≠0)]
    apply Real.log_le_log (by have H:=actualJapanese_ge_one x;positivity)
    have H:=mul_le_mul_of_nonneg_left hx (Real.exp_nonneg 1)
    linarith [glideJapanese_upper hx]

theorem glideLogLevel_two_bounds {x:ℝ}(hx:Real.exp 1≤x):
    Real.log (Real.log x)≤actualLogLevel 2 x ∧
      actualLogLevel 2 x≤Real.log (Real.log x)+Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1):=by
  have hx1:1≤x:=(Real.one_le_exp (by norm_num)).trans hx
  have hl1:1≤Real.log x:=by rw [← Real.log_exp 1];exact Real.log_le_log (by positivity) hx
  have h1:=glideLogLevel_one_bounds hx1
  have hC:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
  change Real.log (Real.log x)≤Real.log (Real.exp 1+actualLogLevel 1 x) ∧ Real.log (Real.exp 1+actualLogLevel 1 x)≤_
  constructor
  · exact Real.log_le_log (zero_lt_one.trans_le hl1) (by linarith [h1.1,Real.exp_pos 1])
  · rw [← Real.log_mul (by linarith : Real.log x≠0) (by have H:=Real.exp_pos 1;linarith : Real.exp 1+Real.log (Real.exp 1+2)+1≠0)]
    apply Real.log_le_log (by have H:=actualLogLevel_ge_one 1 x;positivity)
    have H:=mul_le_mul_of_nonneg_left hl1 (show 0≤Real.exp 1+Real.log (Real.exp 1+2) by positivity)
    linarith [h1.2]

theorem glideLogLevel_two_diff {N M:ℝ}(hN:Real.exp 2≤N)
    (hL:N^(1/2:ℝ)≤M)(hU:M≤N^2):
    |actualLogLevel 2 M-actualLogLevel 2 N|≤Real.log 2+Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1):=by
  let C:=Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1)
  have hN':Real.exp 1≤N:=(Real.exp_le_exp.mpr (by norm_num)).trans hN
  have hM:Real.exp 1≤M:=by
    calc
      _=(Real.exp 2)^(1/2:ℝ):=by rw [← Real.exp_mul];norm_num
      _≤N^(1/2:ℝ):=Real.rpow_le_rpow (by positivity) hN (by norm_num)
      _≤_:=hL
  have h2N:=glideLogLevel_two_bounds hN'
  have h2M:=glideLogLevel_two_bounds hM
  have hN0:0<N:=(Real.exp_pos _).trans_le hN
  have hM0:0<M:=(Real.exp_pos _).trans_le hM
  have hlogN:0<Real.log N:=(by norm_num : (0:ℝ)<2).trans_le (by rw [← Real.log_exp 2];exact Real.log_le_log (by positivity) hN)
  have hlogM:0<Real.log M:=zero_lt_one.trans_le (by rw [← Real.log_exp 1];exact Real.log_le_log (by positivity) hM)
  have hL':Real.log N/2≤Real.log M:=by
    have H:=Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hL
    rwa [Real.log_rpow hN0,show (1/2:ℝ)*Real.log N=Real.log N/2 by ring] at H
  have hU':Real.log M≤2*Real.log N:=by
    have H:=Real.log_le_log hM0 hU
    rwa [Real.log_pow] at H
  have hlogL:Real.log (Real.log N)-Real.log 2≤Real.log (Real.log M):=by
    rw [← Real.log_div hlogN.ne' (by norm_num : (2:ℝ)≠0)]
    exact Real.log_le_log (by positivity) hL'
  have hlogU:Real.log (Real.log M)≤Real.log (Real.log N)+Real.log 2:=by
    rw [add_comm,← Real.log_mul (by norm_num : (2:ℝ)≠0) hlogN.ne']
    exact Real.log_le_log hlogM hU'
  rw [abs_le]
  constructor <;> linarith [h2N.1,h2N.2,h2M.1,h2M.2,hlogL,hlogU]

theorem glideLogStep_lipschitz {x y:ℝ}(hx:0≤x)(hy:0≤y):
    |actualLogStep x-actualLogStep y|≤ |x-y|:=by
  wlog hxy:y≤x generalizing x y
  · have H:=this hy hx (le_of_not_ge hxy)
    rwa [abs_sub_comm (actualLogStep y),abs_sub_comm y x] at H
  have hD:actualLogStep y≤actualLogStep x:=Real.log_le_log (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hD),abs_of_nonneg (sub_nonneg.mpr hxy)]
  unfold actualLogStep
  rw [← Real.log_div (by positivity : Real.exp 1+x≠0) (by positivity : Real.exp 1+y≠0)]
  have hp:0<(Real.exp 1+x)/(Real.exp 1+y):=by positivity
  have H:=Real.log_le_sub_one_of_pos hp
  refine H.trans ?_
  rw [div_sub_one (by positivity : Real.exp 1+y≠0)]
  have he:1≤Real.exp 1+y:=by linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  calc
    _=(x-y)/(Real.exp 1+y):=by ring
    _≤x-y:=div_le_self (sub_nonneg.mpr hxy) he

theorem glideLogLevel_three_diff {N M:ℝ}(hN:Real.exp 2≤N)
    (hL:N^(1/2:ℝ)≤M)(hU:M≤N^2):
    |actualLogLevel 3 M-actualLogLevel 3 N|≤Real.log 2+Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1):=
  (glideLogStep_lipschitz (zero_le_one.trans (actualLogLevel_ge_one 2 M)) (zero_le_one.trans (actualLogLevel_ge_one 2 N))).trans (glideLogLevel_two_diff hN hL hU)

theorem glideLogLevel_ratio {M N:ℕ→ℝ}(hN:Tendsto N atTop atTop)
    (hPower:∀ᶠi:ℕ in atTop,(N i)^(1/2:ℝ)≤M i ∧ M i≤(N i)^2):
    Tendsto (fun i=>actualLogLevel 2 (M i)/actualLogLevel 2 (N i)) atTop (𝓝 1) ∧
    Tendsto (fun i=>actualLogLevel 3 (M i)/actualLogLevel 3 (N i)) atTop (𝓝 1):=by
  let C:=Real.log 2+Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1)
  have hDiff(j:ℕ)(hj:j=2∨j=3):∀ᶠ i in atTop,|actualLogLevel j (M i)-actualLogLevel j (N i)|≤C:=by
    filter_upwards [hN.eventually_ge_atTop (Real.exp 2),hPower] with i hNi hMi
    rcases hj with rfl|rfl
    · exact glideLogLevel_two_diff hNi hMi.1 hMi.2
    · exact glideLogLevel_three_diff hNi hMi.1 hMi.2
  have hRat(j:ℕ)(hj:j=2∨j=3):Tendsto (fun i=>actualLogLevel j (M i)/actualLogLevel j (N i)) atTop (𝓝 1):=by
    have hL:Tendsto (fun i=>actualLogLevel j (N i)) atTop atTop:=(actualLogLevel_atTop j).comp hN
    have hC:Tendsto (fun i=>C/actualLogLevel j (N i)) atTop (𝓝 0):=hL.const_div_atTop _
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) ?_ hC
    filter_upwards [hDiff j hj] with i hi
    rw [Real.dist_eq,div_sub_one (actualLogLevel_pos _ _).ne',abs_div,abs_of_pos (actualLogLevel_pos _ _)]
    exact div_le_div_of_nonneg_right hi (actualLogLevel_pos _ _).le
  exact ⟨hRat 2 (Or.inl rfl),hRat 3 (Or.inr rfl)⟩

theorem glideLogWeight_ratio {M N:ℕ→ℝ}(hN:Tendsto N atTop atTop)
    (hPower:∀ᶠi:ℕ in atTop,(N i)^(1/2:ℝ)≤M i ∧ M i≤(N i)^2)(γ κ:ℝ):
    Tendsto (fun i=>actualLogWeight 0 γ κ (M i)/actualLogWeight 0 γ κ (N i)) atTop (𝓝 1):=by
  obtain ⟨h₂,h₃⟩:=glideLogLevel_ratio hN hPower
  have H₂:= (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp h₂
  have H₃:= (Real.continuousAt_rpow_const 1 κ (Or.inl one_ne_zero)).tendsto.comp h₃
  have H:=H₂.mul H₃
  simp only [Real.one_rpow,mul_one] at H
  convert H using 1
  funext i
  unfold actualLogWeight
  simp only [Real.rpow_zero,one_mul,Function.comp_apply]
  rw [Real.div_rpow (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le,Real.div_rpow (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le]
  ring

end
end R532
