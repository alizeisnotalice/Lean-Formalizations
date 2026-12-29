module
public import R532.ActualGammaOscillatoryLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualJapanese_fixed_scaled {y:ℝ}(hy:0<y):
    Tendsto (fun N:ℝ=>actualJapanese (N*y)/N) atTop (𝓝 y):=by
  have H:Tendsto (fun N:ℝ=>N⁻¹^2+y^2) atTop (𝓝 (y^2)):=by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2 |>.add (tendsto_const_nhds (x:=y^2))
  have hS:Tendsto (fun N:ℝ=>Real.sqrt (N⁻¹^2+y^2)) atTop (𝓝 y):=by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_pos hy] using
      (Real.continuous_sqrt.tendsto (y^2)).comp H
  apply hS.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  have he:N⁻¹^2+y^2=(1+(N*y)^2)/N^2:=by field_simp <;> ring
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos hN]
  rfl

theorem actualJapanese_fixed_ratio {y:ℝ}(hy:0<y):
    Tendsto (fun N:ℝ=>actualJapanese (N*y)/actualJapanese N) atTop (𝓝 y):=by
  have hA:=actualJapanese_fixed_scaled hy
  have hB:Tendsto (fun N:ℝ=>actualJapanese N/N) atTop (𝓝 1):=by
    simpa using actualJapanese_fixed_scaled (show (0:ℝ)<1 by norm_num)
  have H:=hA.div hB one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  change (actualJapanese (N*y)/N)/(actualJapanese N/N)=_
  field_simp [hN.ne',(zero_lt_one.trans_le (actualJapanese_ge_one N)).ne']

theorem actualLogStep_fixed_ratio_limit {ι:Type*}{l:Filter ι}{F G:ι→ℝ}{c:ℝ}
    (hF:Tendsto F l atTop)(hG:Tendsto G l atTop)(hc:0<c)
    (hRatio:Tendsto (fun t=>F t/G t) l (𝓝 c)):
    Tendsto (fun t=>actualLogStep (F t)/actualLogStep (G t)) l (𝓝 1):=by
  have hE:Tendsto (fun t=>Real.exp 1/G t) l (𝓝 0):=hG.const_div_atTop _
  have hP:Tendsto (fun t=>(Real.exp 1+F t)/(Real.exp 1+G t)) l (𝓝 c):=by
    have h1:=hE.add hRatio
    have h2:=hE.add (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [zero_add] at h1 h2
    have H:=h1.div h2 one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [hG.eventually (eventually_gt_atTop (0:ℝ))] with t ht
    change (Real.exp 1/G t+F t/G t)/(Real.exp 1/G t+1)=_
    have H':Real.exp 1+G t≠0:=(add_pos (Real.exp_pos _) ht).ne'
    field_simp [ht.ne',H']
  have hD:Tendsto (fun t=>actualLogStep (F t)-actualLogStep (G t)) l (𝓝 (Real.log c)):=by
    have H:Tendsto (fun t=>Real.log ((Real.exp 1+F t)/(Real.exp 1+G t))) l (𝓝 (Real.log c)):=
      (Real.continuousAt_log hc.ne').tendsto.comp hP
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

theorem actualLogLevel_fixed_ratio_limit {y:ℝ}(hy:0<y)(j:ℕ):
    Tendsto (fun N:ℝ=>actualLogLevel (j+1) (N*y)/actualLogLevel (j+1) N) atTop (𝓝 1):=by
  have hN:Tendsto (fun N:ℝ=>N*y) atTop atTop:=tendsto_id.atTop_mul_const hy
  induction j with
  | zero=>exact actualLogStep_fixed_ratio_limit (actualJapanese_atTop.comp hN) actualJapanese_atTop hy (actualJapanese_fixed_ratio hy)
  | succ j ih=>
    exact actualLogStep_fixed_ratio_limit (F:=fun N=>actualLogLevel (j+1) (N*y))
      (G:=actualLogLevel (j+1)) ((actualLogLevel_atTop _).comp hN) (actualLogLevel_atTop _) zero_lt_one ih

theorem actualLogWeight_fixed_ratio_limit {y:ℝ}(hy:0<y)(γ κ τ:ℝ):
    Tendsto (fun N:ℝ=>actualLogWeight γ κ τ (N*y)/actualLogWeight γ κ τ N) atTop (𝓝 1):=by
  have h₁:Tendsto (fun t=>(actualLogLevel 1 (t*y)/actualLogLevel 1 t)^γ) atTop (𝓝 1):=by
    simpa using (actualLogLevel_fixed_ratio_limit hy 0).rpow_const (p:=γ) (Or.inl one_ne_zero)
  have h₂:Tendsto (fun t=>(actualLogLevel 2 (t*y)/actualLogLevel 2 t)^κ) atTop (𝓝 1):=by
    simpa using (actualLogLevel_fixed_ratio_limit hy 1).rpow_const (p:=κ) (Or.inl one_ne_zero)
  have h₃:Tendsto (fun t=>(actualLogLevel 3 (t*y)/actualLogLevel 3 t)^τ) atTop (𝓝 1):=by
    simpa using (actualLogLevel_fixed_ratio_limit hy 2).rpow_const (p:=τ) (Or.inl one_ne_zero)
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

def actualBesselWeight (s γ κ τ N y:ℝ):ℝ:=actualWeightAmplitude s γ κ τ N (y-1)

theorem actualBesselWeight_exact (s γ κ τ:ℝ){N:ℝ}(hN:1≤N)(y:ℝ):
    actualBesselWeight s γ κ τ N y=(actualJapanese (N*y)/N)^(-s)*
      (actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)):=by
  unfold actualBesselWeight
  rw [actualWeightAmplitude_exact s γ κ τ hN,show 1+(y-1)=y by ring]

theorem actualBesselWeight_limit (s γ κ τ:ℝ){y:ℝ}(hy:0<y):
    Tendsto (fun N:ℝ=>actualBesselWeight s γ κ τ N y) atTop (𝓝 (y^(-s))):=by
  have hJ:=(actualJapanese_fixed_scaled hy).rpow_const (p:= -s) (Or.inl hy.ne')
  have hW:=(actualLogWeight_fixed_ratio_limit hy γ κ τ).inv₀ one_ne_zero
  rw [inv_one] at hW
  have H:=hJ.mul hW
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  change (actualJapanese (N*y)/N)^(-s)*(actualLogWeight γ κ τ (N*y)/actualLogWeight γ κ τ N)⁻¹=_
  rw [inv_div,actualBesselWeight_exact s γ κ τ hN]

end
end R532
