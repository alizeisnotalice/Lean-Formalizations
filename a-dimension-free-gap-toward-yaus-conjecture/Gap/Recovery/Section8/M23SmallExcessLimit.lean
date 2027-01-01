module
public import Gap.Recovery.Section8.M23MarkerSmallLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem actual_M23_small_excess_limit {C M:ℝ}{q main d K:ℕ→ℝ≥0∞}{H A:ℝ≥0∞}{D:ℝ→ℝ}
    (hH:H≠⊤)(hA:A≠⊤)(hd:Tendsto d atTop (𝓝 0))(hK:∀ᶠk in atTop,K k≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,q k≤main k+A*(ENNReal.ofReal (D L)*d k+
           ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k)):
    Tendsto (fun k=>q k-main k) atTop (𝓝 0):=by
  have ha:∀L:ℝ,0≤L→∀ᶠk in atTop,q k-main k≤A*(ENNReal.ofReal (D L)*d k+
           ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k):=by
    intro L hL
    filter_upwards [hB L hL] with k hk
    exact tsub_le_iff_right.mpr (by simpa only [add_comm] using hk)
  apply tendsto_order.2
  constructor
  · intro a ha;exact (not_lt_of_ge (bot_le : (0:ℝ≥0∞)≤a) ha).elim
  · intro a ha'
    by_cases hA₀:A=0
    · filter_upwards [ha 0 le_rfl] with k hk
      rw [hA₀,zero_mul] at hk
      exact hk.trans_lt ha'
    · let E L:=ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))
      have hE:Tendsto (fun L:ℝ=>A*(E L*H)) atTop (𝓝 0):=by
        have h:=ENNReal.Tendsto.mul_const (M23_small_marker_gaussian C M) (Or.inr hH)
        rw [zero_mul] at h
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hA)
      have hPos:0<a/2:=ENNReal.div_pos ha'.ne' (by norm_num)
      obtain ⟨L,hL,hSmall⟩:∃L:ℝ,0≤L∧A*(E L*H)<a/2:=((hE.eventually (gt_mem_nhds hPos)).and (eventually_ge_atTop 0)).exists.imp fun L h=>⟨h.2,h.1⟩
      have hD:Tendsto (fun k=>A*(ENNReal.ofReal (D L)*d k)) atTop (𝓝 0):=by
        have h:=ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofReal_ne_top : (0:ℝ≥0∞)≠0∨ENNReal.ofReal (D L)≠⊤)
        rw [mul_zero] at h
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hA)
      filter_upwards [ha L hL,hK,hD.eventually (gt_mem_nhds hPos)] with k hq hk hd'
      have hS:A*(E L*K k)<a/2:=(mul_le_mul' le_rfl (mul_le_mul' le_rfl hk)).trans_lt hSmall
      have hA':A*(ENNReal.ofReal (D L)*d k)+A*(E L*K k)<a/2+a/2:=ENNReal.add_lt_add hd' hS
      have hEq:a/2+a/2=a:=by rw [←two_mul,ENNReal.mul_div_cancel (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num: (2:ℝ≥0∞)≠⊤)]
      rw [mul_add] at hq
      exact hq.trans_lt (hA'.trans_eq hEq)
end YauGap.Recovery
