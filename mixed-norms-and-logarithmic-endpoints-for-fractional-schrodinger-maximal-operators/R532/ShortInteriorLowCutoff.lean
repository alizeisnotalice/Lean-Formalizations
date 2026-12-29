module
public import R532.ShortInteriorLowPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowCutoff (A u:ℝ):ℝ:=glideCutoff (u/A)

theorem shortInteriorLowCutoff_smooth (A:ℝ):ContDiff ℝ ∞ (shortInteriorLowCutoff A):=glideCutoff_smooth.comp (contDiff_id.div_const A)

theorem shortInteriorLowCutoff_jets {α:ℝ}(hα:0<α):∃C>0,∀A>0,∀u>0,u≤2*A→
    |shortInteriorLowCutoff A u|≤1 ∧ u* |deriv (shortInteriorLowCutoff A) u|≤C*(u/A)^α ∧
    u^2* |deriv (deriv (shortInteriorLowCutoff A)) u|≤C*(u/A)^α:=by
  obtain ⟨B,hB,hD⟩:=shortInteriorHighCut_deriv_bounds
  refine ⟨12*B+1,by positivity,?_⟩
  intro A hA u hu huA
  have hv:0<u/A:=div_pos hu hA
  have hv2:u/A≤2:=(div_le_iff₀ hA).2 (by linarith)
  have hF:∀v:ℝ,deriv (shortInteriorLowCutoff A) v=deriv glideCutoff (v/A)/A:=by
    intro v
    have H:=((glideCutoff_smooth.differentiable (by simp) (v/A)).hasDerivAt.comp v ((hasDerivAt_id v).div_const A)).deriv
    change deriv (shortInteriorLowCutoff A) v=_ at H
    rw [H,one_div,div_eq_mul_inv] <;> ring
  have hFF:deriv (deriv (shortInteriorLowCutoff A)) u=deriv (deriv glideCutoff) (u/A)/A^2:=by
    rw [funext hF]
    have hG:ContDiff ℝ ∞ (deriv glideCutoff):=glideCutoff_smooth.deriv'
    have H:=(((hG.differentiable (by simp) (u/A)).hasDerivAt.comp u ((hasDerivAt_id u).div_const A)).div_const A).deriv
    change deriv (fun v=>deriv glideCutoff (v/A)/A) u=_ at H
    rw [H];field_simp <;> ring
  refine ⟨by unfold shortInteriorLowCutoff;rw [abs_of_nonneg (glideCutoff_bounds _).1];exact (glideCutoff_bounds _).2,?_⟩
  by_cases hv1:u/A<1
  · have hConst:glideCutoff=ᶠ[𝓝 (u/A)] fun _:ℝ=>1:=by
      filter_upwards [eventually_gt_nhds hv,eventually_lt_nhds hv1] with w hw hw'
      exact glideCutoff_one (by rw [abs_of_pos hw];exact hw'.le)
    have h1:deriv glideCutoff (u/A)=0:=by rw [hConst.deriv_eq,deriv_const]
    have h2:deriv (deriv glideCutoff) (u/A)=0:=by rw [hConst.deriv.deriv_eq];simp
    simp only [hF,hFF,h1,h2,zero_div,abs_zero,mul_zero]
    exact ⟨by positivity,by positivity⟩
  · have hV1:1≤u/A:=le_of_not_gt hv1
    have hG:∀v:ℝ,deriv shortInteriorHighCut v= -deriv glideCutoff v:=by intro v;exact (((glideCutoff_smooth.differentiable (by simp) v).hasDerivAt).const_sub 1).deriv
    have hG2:∀v:ℝ,deriv (deriv shortInteriorHighCut) v= -deriv (deriv glideCutoff) v:=by
      intro v;rw [funext hG];change deriv (-(deriv glideCutoff)) v=_;rw [deriv.neg]
    have hB1:=hD (u/A) hV1
    rw [hG,hG2,abs_neg,abs_neg] at hB1
    have hP:1≤(u/A)^α:=Real.one_le_rpow hV1 hα.le
    have hU:(u/A)⁻¹≤1:=(inv_le_one₀ hv).2 hV1
    have hB':|deriv glideCutoff (u/A)|≤B:=hB1.1.trans (mul_le_of_le_one_right hB.le (pow_le_one₀ (by positivity) hU))
    have hB'':|deriv (deriv glideCutoff) (u/A)|≤3*B:=(hB1.2.trans (mul_le_of_le_one_right hB.le (pow_le_one₀ (by positivity) hU))).trans (by linarith)
    rw [hF,hFF,abs_div,abs_of_pos hA,abs_div,abs_of_nonneg (sq_nonneg A)]
    have h1:u*(|deriv glideCutoff (u/A)|/A)≤2*B:=by rw [show u*(|deriv glideCutoff (u/A)|/A)=(u/A)* |deriv glideCutoff (u/A)| by ring];exact mul_le_mul hv2 hB' (abs_nonneg _) (by norm_num)
    have h2:u^2*(|deriv (deriv glideCutoff) (u/A)|/A^2)≤12*B:=by
      rw [show u^2*(|deriv (deriv glideCutoff) (u/A)|/A^2)=(u/A)^2* |deriv (deriv glideCutoff) (u/A)| by ring]
      have H:=pow_le_pow_left₀ hv.le hv2 2
      exact (mul_le_mul H hB'' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact ⟨h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤12*B+1 by positivity)]),h2.trans (by nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤12*B+1 by positivity)])⟩

end
end R532
