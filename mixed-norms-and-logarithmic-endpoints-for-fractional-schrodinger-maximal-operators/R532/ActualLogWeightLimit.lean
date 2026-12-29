module
public import R532.ActualLogWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualJapanese_scaled_limit {ι:Type*}{l:Filter ι}{N Y:ι→ℝ}
    (hN:Tendsto N l atTop)(hY:Tendsto Y l (𝓝 1)):
    Tendsto (fun t=>actualJapanese (N t*Y t)/N t) l (𝓝 1):=by
  have hI:Tendsto (fun t=>(N t)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp hN
  have H: Tendsto (fun t=>(N t)⁻¹^2+(Y t)^2) l (𝓝 1):=by
    simpa using (hI.pow 2).add (hY.pow 2)
  have hS: Tendsto (fun t=>Real.sqrt ((N t)⁻¹^2+(Y t)^2)) l (𝓝 1):=by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp H
  apply hS.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have hh: (N t)⁻¹^2+(Y t)^2=(1+(N t*Y t)^2)/(N t)^2:=by field_simp <;> ring
  rw [hh,Real.sqrt_div (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos ht]
  rfl

theorem actualJapanese_ratio_limit {ι:Type*}{l:Filter ι}{N Y:ι→ℝ}
    (hN:Tendsto N l atTop)(hY:Tendsto Y l (𝓝 1)):
    Tendsto (fun t=>actualJapanese (N t*Y t)/actualJapanese (N t)) l (𝓝 1):=by
  have hJ:=actualJapanese_scaled_limit hN hY
  have hJ0:Tendsto (fun t=>actualJapanese (N t)/N t) l (𝓝 1):=by
    simpa using actualJapanese_scaled_limit hN (tendsto_const_nhds (x:=(1:ℝ)))
  have hD:=hJ.div hJ0 one_ne_zero
  rw [div_self one_ne_zero] at hD
  apply hD.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  change (actualJapanese (N t*Y t)/N t)/(actualJapanese (N t)/N t)=_
  field_simp [ht.ne', (zero_lt_one.trans_le (actualJapanese_ge_one (N t))).ne']

/-- The exact nested logarithm operation preserves ratios tending to 1
at positive infinity. No asymptotic slow-variation assumption. -/
theorem actualLogStep_ratio_limit {ι:Type*}{l:Filter ι}{F G:ι→ℝ}
    (hF:Tendsto F l atTop)(hG:Tendsto G l atTop)
    (hRatio:Tendsto (fun t=>F t/G t) l (𝓝 1)):
    Tendsto (fun t=>actualLogStep (F t)/actualLogStep (G t)) l (𝓝 1):=by
  have hE:Tendsto (fun t=>Real.exp 1/G t) l (𝓝 0):=hG.const_div_atTop _
  have hP:Tendsto (fun t=>(Real.exp 1+F t)/(Real.exp 1+G t)) l (𝓝 1):=by
    have h1:=hE.add hRatio
    have h2:=hE.add (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [zero_add] at h1 h2
    have H:=h1.div h2 one_ne_zero
    rw [div_self one_ne_zero] at H
    apply H.congr'
    filter_upwards [hG.eventually (eventually_gt_atTop (0:ℝ))] with t ht
    change (Real.exp 1/G t+F t/G t)/(Real.exp 1/G t+1)=_
    have H':Real.exp 1+G t≠0:=(add_pos (Real.exp_pos _) ht).ne'
    field_simp [ht.ne',H']
  have hD:Tendsto (fun t=>actualLogStep (F t)-actualLogStep (G t)) l (𝓝 0):=by
    have H: Tendsto (fun t=>Real.log ((Real.exp 1+F t)/(Real.exp 1+G t))) l (𝓝 0):=by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hP
    apply H.congr'
    filter_upwards [hF.eventually (eventually_gt_atTop (0:ℝ)),
      hG.eventually (eventually_gt_atTop (0:ℝ))] with t ht1 ht2
    exact Real.log_div (add_pos (Real.exp_pos _) ht1).ne' (add_pos (Real.exp_pos _) ht2).ne'
  have H:=hD.div_atTop (actualLogStep_atTop.comp hG)
  have H':=H.add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at H'
  apply H'.congr'
  filter_upwards [hG.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have hn:actualLogStep (G t)≠0:=(zero_lt_one.trans_le (actualLogStep_ge_one ht.le)).ne'
  change (actualLogStep (F t)-actualLogStep (G t))/actualLogStep (G t)+1=_
  field_simp <;> ring

theorem actualLogLevel_ratio_limit {ι:Type*}{l:Filter ι}{N Y:ι→ℝ}
    (hN:Tendsto N l atTop)(hY:Tendsto Y l (𝓝 1))(j:ℕ):
    Tendsto (fun t=>actualLogLevel j (N t*Y t)/actualLogLevel j (N t)) l (𝓝 1):=by
  have hNY:Tendsto (fun t=>N t*Y t) l atTop:=by
    apply tendsto_atTop_mono' l _ (hN.atTop_mul_const (show (0:ℝ)<1/2 by norm_num))
    filter_upwards [hN.eventually (eventually_ge_atTop (0:ℝ)),
      hY.eventually (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num))] with t ht hY'
    exact mul_le_mul_of_nonneg_left hY'.le ht
  induction j with
  | zero=>exact actualJapanese_ratio_limit hN hY
  | succ j ih=>
    exact actualLogStep_ratio_limit (F:=fun t=>actualLogLevel j (N t*Y t)) (G:=fun t=>actualLogLevel j (N t))
      ((actualLogLevel_atTop j).comp hNY) ((actualLogLevel_atTop j).comp hN) ih

theorem actualLogWeight_ratio_limit {ι:Type*}{l:Filter ι}{N Y:ι→ℝ}
    (hN:Tendsto N l atTop)(hY:Tendsto Y l (𝓝 1))(γ κ τ:ℝ):
    Tendsto (fun t=>actualLogWeight γ κ τ (N t*Y t)/actualLogWeight γ κ τ (N t)) l (𝓝 1):=by
  have h₁: Tendsto (fun t=>(actualLogLevel 1 (N t*Y t)/actualLogLevel 1 (N t))^γ) l (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 1).rpow_const (p:=γ) (Or.inl one_ne_zero)
  have h₂: Tendsto (fun t=>(actualLogLevel 2 (N t*Y t)/actualLogLevel 2 (N t))^κ) l (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 2).rpow_const (p:=κ) (Or.inl one_ne_zero)
  have h₃: Tendsto (fun t=>(actualLogLevel 3 (N t*Y t)/actualLogLevel 3 (N t))^τ) l (𝓝 1):=by
    simpa using (actualLogLevel_ratio_limit hN hY 3).rpow_const (p:=τ) (Or.inl one_ne_zero)
  have H:=(h₁.mul h₂).mul h₃
  simp only [mul_one] at H
  apply H.congr'
  apply Eventually.of_forall
  intro t
  simp only [Real.div_rpow (actualLogLevel_pos 1 _).le (actualLogLevel_pos 1 _).le,
    Real.div_rpow (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le,
    Real.div_rpow (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le,
    actualLogWeight]
  ring

end
end R532
