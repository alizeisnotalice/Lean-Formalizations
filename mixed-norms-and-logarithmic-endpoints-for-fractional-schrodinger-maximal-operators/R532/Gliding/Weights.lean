module
public import R532.Gliding.Finish
public import R532.ActualLogWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical Topology ENNReal NNReal FourierTransform SchwartzMap BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Every signed real power has polynomial derivative bounds on a
positive half-line bounded away from its singularity. -/
theorem glideRpow_bound (r:ℝ)(N:ℕ):
    ∃(k:ℕ)(C:ℝ),0 ≤ C ∧ ∀n ≤ N,∀x ∈ Ioi (1/2:ℝ),
      ‖iteratedFDerivWithin ℝ n (fun y:ℝ=>y^r) (Ioi (1/2:ℝ)) x‖ ≤ C*(1+‖x‖)^k:=by
  obtain ⟨k,hk⟩:=exists_nat_ge (max 0 r)
  let A:ℝ:=∑i ∈ Finset.range (N+1),‖Polynomial.eval r (descPochhammer ℝ i)‖
  let B:ℝ:=2^(|r|+(N:ℝ))
  have hA:0 ≤ A:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hB:1 ≤ B:=Real.one_le_rpow (by norm_num) (by positivity)
  have hB0:0 ≤ B:=zero_le_one.trans hB
  refine ⟨k,A*B,mul_nonneg hA hB0,?_⟩
  intro n hn x hx
  have hx':0<x:=by exact (by norm_num : (0:ℝ)<1/2).trans hx
  have hdiff:ContDiffAt ℝ n (fun y:ℝ=>y^r) x:=Real.contDiffAt_rpow_const (Or.inl hx'.ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn hdiff hx,
    iteratedDeriv_eq_iterate,Real.iter_deriv_rpow_const,norm_mul]
  have hCoef:‖Polynomial.eval r (descPochhammer ℝ n)‖ ≤ A:=
    Finset.single_le_sum (s:=Finset.range (N+1)) (f:=fun i=>‖Polynomial.eval r (descPochhammer ℝ i)‖) (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hPow:‖x^(r-(n:ℝ))‖ ≤ B*(1+‖x‖)^k:=by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _)]
    by_cases hX:1 ≤ x
    · have hExp:r-(n:ℝ) ≤ k:=by linarith [le_max_right (0:ℝ) r, Nat.cast_nonneg (α:=ℝ) n]
      calc
        _ ≤ x^(k:ℝ):=Real.rpow_le_rpow_of_exponent_le hX hExp
        _=(x:ℝ)^k:=Real.rpow_natCast _ _
        _ ≤ (1+‖x‖)^k:=pow_le_pow_left₀ hx'.le (by rw [Real.norm_of_nonneg hx'.le];linarith) _
        _ ≤ _:=le_mul_of_one_le_left (by positivity) hB
    · have hx1:x ≤ 1:=le_of_not_ge hX
      have hExp:-(|r|+(N:ℝ)) ≤ r-(n:ℝ):=by linarith [neg_abs_le r,show (n:ℝ) ≤ N by exact_mod_cast hn]
      calc
        _ ≤ x^(-(|r|+(N:ℝ))):=Real.rpow_le_rpow_of_exponent_ge hx' hx1 hExp
        _=(x⁻¹)^(|r|+(N:ℝ)):=by rw [Real.rpow_neg hx'.le,Real.inv_rpow hx'.le]
        _ ≤ B:=Real.rpow_le_rpow (inv_nonneg.mpr hx'.le) (by
          have h:1/2 ≤ x:=hx.le
          exact (inv_le_comm₀ hx' (by norm_num : (0:ℝ)<2)).mpr (by simpa using h)) (by positivity)
        _ ≤ _:=le_mul_of_one_le_right hB0 (one_le_pow₀ (by linarith [norm_nonneg x]))
  exact (mul_le_mul hCoef hPow (norm_nonneg _) hA).trans_eq (by ring)

theorem glideRpow_comp {f:ℝ → ℝ}(hf:f.HasTemperateGrowth)(hPos:∀x,1 ≤ f x)(r:ℝ):
    (fun x=>f x^r).HasTemperateGrowth:=by
  refine Function.HasTemperateGrowth.comp' (g:=fun y:ℝ=>y^r) (f:=f) (t:=Ioi (1/2:ℝ)) ?_ isOpen_Ioi.uniqueDiffOn ?_ ?_ hf
  · rintro _ ⟨x,rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hPos x)
  · exact contDiffOn_fun_id.rpow_const_of_ne (fun x hx=>(lt_trans (by norm_num) hx).ne')
  · intro N;obtain ⟨k,C,hC,hU⟩:=glideRpow_bound r N;exact ⟨k,C,hC,hU⟩

theorem glideLog_bound (N:ℕ):
    ∃(k:ℕ)(C:ℝ),0 ≤ C ∧ ∀n ≤ N,∀x ∈ Ioi (1/2:ℝ),
      ‖iteratedFDerivWithin ℝ n Real.log (Ioi (1/2:ℝ)) x‖ ≤ C*(1+‖x‖)^k:=by
  obtain ⟨k,A,hA,hR⟩:=glideRpow_bound (-1) N
  refine ⟨k+1,A+2,by positivity,?_⟩
  intro n hn x hx
  have hx':0<x:=(by norm_num : (0:ℝ)<1/2).trans hx
  cases n with
  | zero=>
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,iteratedDerivWithin_zero,Real.norm_eq_abs]
    have hInv:x⁻¹ ≤ 2:=(inv_le_comm₀ hx' (by norm_num : (0:ℝ)<2)).mpr (by simpa using hx.le)
    have hLog:|Real.log x| ≤ 2*(1+‖x‖):=by
      rw [abs_le,Real.norm_of_nonneg hx'.le]
      constructor
      · linarith [Real.neg_inv_le_log hx'.le]
      · linarith [Real.log_le_self hx'.le]
    exact hLog.trans (mul_le_mul (by linarith) (by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [norm_nonneg x]))) (by positivity) (by positivity))
  | succ n=>
    have hdiff:ContDiffAt ℝ (n+1:ℕ) Real.log x:=Real.contDiffAt_log.mpr hx'.ne'
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn hdiff hx,
      iteratedDeriv_succ']
    have hEq:deriv Real.log=(fun y:ℝ=>y^(-1:ℝ)):=by funext y;rw [Real.deriv_log,Real.rpow_neg_one]
    rw [hEq]
    have hD:ContDiffAt ℝ n (fun y:ℝ=>y^(-1:ℝ)) x:=Real.contDiffAt_rpow_const (Or.inl hx'.ne')
    have H:=hR n (by omega) x hx
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn hD hx] at H
    exact H.trans (mul_le_mul (by linarith) (by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x])) (by positivity) (by positivity))

theorem glideLog_comp {f:ℝ → ℝ}(hf:f.HasTemperateGrowth)(hPos:∀x,1 ≤ f x):
    (fun x=>Real.log (f x)).HasTemperateGrowth:=by
  refine Function.HasTemperateGrowth.comp' (g:=Real.log) (f:=f) (t:=Ioi (1/2:ℝ)) ?_ isOpen_Ioi.uniqueDiffOn ?_ ?_ hf
  · rintro _ ⟨x,rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hPos x)
  · exact contDiffOn_fun_id.log (fun x hx=>(lt_trans (by norm_num) hx).ne')
  · intro N;obtain ⟨k,C,hC,hU⟩:=glideLog_bound N;exact ⟨k,C,hC,hU⟩

theorem glideJapanese_temperate:actualJapanese.HasTemperateGrowth:=by
  have H:=Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (1/2:ℝ)
  convert H using 1
  funext x
  rw [actualJapanese,Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs]

theorem glideLogLevel_temperate (j:ℕ):(actualLogLevel j).HasTemperateGrowth:=by
  induction j with
  | zero=>exact glideJapanese_temperate
  | succ j ih=>
    have H:Function.HasTemperateGrowth (fun x=>Real.exp 1+actualLogLevel j x):=Function.HasTemperateGrowth.add (by fun_prop) ih
    exact glideLog_comp H (fun x=>by change 1≤Real.exp 1+actualLogLevel j x;linarith [Real.exp_pos 1,actualLogLevel_ge_one j x])

theorem glideLogWeight_temperate (γ κ τ:ℝ):(actualLogWeight γ κ τ).HasTemperateGrowth:=by
  unfold actualLogWeight
  exact ((glideRpow_comp (glideLogLevel_temperate 1) (actualLogLevel_ge_one 1) γ).mul
    (glideRpow_comp (glideLogLevel_temperate 2) (actualLogLevel_ge_one 2) κ)).mul
    (glideRpow_comp (glideLogLevel_temperate 3) (actualLogLevel_ge_one 3) τ)

def glidePaperSymbol (s γ κ τ:ℝ)(η:ℝ):ℂ:=
  (actualJapanese (2*Real.pi*η)^s*actualLogWeight γ κ τ (2*Real.pi*η):ℝ)

theorem glidePaperSymbol_temperate (s γ κ τ:ℝ):(glidePaperSymbol s γ κ τ).HasTemperateGrowth:=by
  have H:Function.HasTemperateGrowth (fun x=>actualJapanese x^s*actualLogWeight γ κ τ x):=
    (glideRpow_comp glideJapanese_temperate actualJapanese_ge_one s).mul (glideLogWeight_temperate γ κ τ)
  have hS:Function.HasTemperateGrowth (fun η:ℝ=>2*Real.pi*η):=by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (H.comp hS)

def glidePaperInputs (p:ℕ → ℝ≥0∞)(hp:∀j,1 ≤ p j)(s γ κ τ:ℝ):GlideInputs where
  p:=p
  p_ge:=hp
  symbol:=fun _=>glidePaperSymbol s γ κ τ
  smooth:=fun _=>glidePaperSymbol_temperate s γ κ τ

end
end R532
