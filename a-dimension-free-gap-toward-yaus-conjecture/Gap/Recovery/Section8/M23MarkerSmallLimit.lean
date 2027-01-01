module
public import Gap.Recovery.Section8.ActualM20SmallLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Transport Comparison Heat Moving Selection
open scoped ENNReal Topology
theorem M23_small_marker_gaussian (C M:ℝ):
    Tendsto (fun L:ℝ=>ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))) atTop (𝓝 0):=by
  have hRate:0<Comparison.rate:=by unfold Comparison.rate bandHeatExponent;positivity
  have hPow:Tendsto (fun L:ℝ=>L^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have hExp:Tendsto (fun L:ℝ=>Real.exp (-(Comparison.rate*L^2))) atTop (𝓝 0):=by
    apply Real.tendsto_exp_atBot.comp
    have h: Tendsto (fun L:ℝ=> -Comparison.rate*L^2) atTop atBot:=(tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hRate)).comp hPow
    simpa only [neg_mul] using h
  have hL:=hExp.const_mul (transportConstant C)
  have hE:Tendsto (fun L:ℝ=>ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))) atTop (𝓝 0):=by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_apply,Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL)
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.ofReal_ne_top)

theorem actual_M23_small_marker_limit {C M:ℝ}{q d K:ℕ→ℝ≥0∞}{H:ℝ≥0∞}{D:ℝ→ℝ}
    (hH:H≠⊤)(hd:Tendsto d atTop (𝓝 0))(hK:∀ᶠk in atTop,K k≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,q k≤ENNReal.ofReal (D L)*d k+
           ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k):
    Tendsto q atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro a ha;exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞)≤a) ha).elim
  · intro a ha
    let E L:=ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2)))
    have hE:Tendsto (fun L:ℝ=>E L*H) atTop (𝓝 0):=by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const (M23_small_marker_gaussian C M) (Or.inr hH)
    have hPos:0<a/2:=ENNReal.div_pos ha.ne' (by norm_num)
    have hEv:∀ᶠL:ℝ in atTop,E L*H<a/2:=hE.eventually (gt_mem_nhds hPos)
    obtain ⟨L,hL,hSmall⟩:∃L:ℝ,0≤L∧E L*H<a/2:=(hEv.and (eventually_ge_atTop 0)).exists.imp fun L h=>⟨h.2,h.1⟩
    have hD:Tendsto (fun k=>ENNReal.ofReal (D L)*d k) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hB L hL,hK,hD.eventually (gt_mem_nhds hPos)] with k hq hk hd'
    have hS:E L*K k<a/2:=(mul_le_mul' le_rfl hk).trans_lt hSmall
    have hA:(ENNReal.ofReal (D L)*d k+E L*K k)<a/2+a/2:=ENNReal.add_lt_add hd' hS
    have hEq:a/2+a/2=a:=by rw [←two_mul,ENNReal.mul_div_cancel (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num: (2:ℝ≥0∞)≠⊤)]
    exact hq.trans_lt (hA.trans_eq hEq)
end YauGap.Recovery
