module
public import Gap.Recovery.Section8.ActualM20VectorTraceSmall
public import Mathlib.MeasureTheory.Integral.ExpDecay
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1700000 in
theorem M20_small_gaussian (c C r:ℝ):
    Tendsto (fun L:ℝ=>ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*Comparison.gainExponent))) atTop (𝓝 0):=by
  have hRate:0<Comparison.rate:=by unfold Comparison.rate bandHeatExponent;positivity
  have hPow:Tendsto (fun L:ℝ=>L^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have hExp:Tendsto (fun L:ℝ=>Real.exp (-(Comparison.rate*L^2))) atTop (𝓝 0):=by
    apply Real.tendsto_exp_atBot.comp
    have h: Tendsto (fun L:ℝ=> -Comparison.rate*L^2) atTop atBot:=(tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hRate)).comp hPow
    simpa only [neg_mul] using h
  have hL:=(((hExp.mul_const (residence c C)).const_mul (transportConstant C)).mul_const (r^(2*Comparison.gainExponent)))
  simp only [zero_mul,mul_zero] at hL
  simpa only [ENNReal.ofReal_zero,Function.comp_apply,Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL)

set_option maxHeartbeats 1800000 in
theorem actual_M20_small_limit {c C r:ℝ}{q d K:ℕ→ℝ≥0∞}{H:ℝ≥0∞}
    (hH:H≠⊤)(hd:Tendsto d atTop (𝓝 0))(hK:∀ᶠk in atTop,K k≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,q k≤2*(ENNReal.ofReal (M20NearConstant c C r L)*d k+
      ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*Comparison.gainExponent))*K k)):
    Tendsto q atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro a ha;exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞)≤a) ha).elim
  · intro a ha
    let E L:=ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*Comparison.gainExponent))
    have hE:Tendsto (fun L:ℝ=>E L*H) atTop (𝓝 0):=by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const (M20_small_gaussian c C r) (Or.inr hH)
    have hPos:0<a/4:=ENNReal.div_pos ha.ne' (by norm_num)
    have hEv:∀ᶠL:ℝ in atTop,E L*H<a/4:=hE.eventually (gt_mem_nhds hPos)
    obtain ⟨L,hL,hSmall⟩:∃L:ℝ,0≤L∧E L*H<a/4:=(hEv.and (eventually_ge_atTop 0)).exists.imp fun L h=>⟨h.2,h.1⟩
    have hD:Tendsto (fun k=>ENNReal.ofReal (M20NearConstant c C r L)*d k) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hB L hL,hK,hD.eventually (gt_mem_nhds hPos)] with k hq hk hd'
    have hS:E L*K k<a/4:=(mul_le_mul' le_rfl hk).trans_lt hSmall
    have hA:(ENNReal.ofReal (M20NearConstant c C r L)*d k+E L*K k)<a/4+a/4:=ENNReal.add_lt_add hd' hS
    refine hq.trans_lt ?_
    have hA':2*(ENNReal.ofReal (M20NearConstant c C r L)*d k+E L*K k)<2*(a/4+a/4):=
      by simpa only [mul_comm (2:ℝ≥0∞)] using ENNReal.mul_lt_mul_left (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤) hA
    have hEq:2*(a/4+a/4)=a:=by
      rw [←two_mul,←mul_assoc,show (2:ℝ≥0∞)*2=4 by norm_num,ENNReal.mul_div_cancel (by norm_num: (4:ℝ≥0∞)≠0) (by norm_num: (4:ℝ≥0∞)≠⊤)]
    exact hA'.trans_eq hEq
end YauGap.Recovery
