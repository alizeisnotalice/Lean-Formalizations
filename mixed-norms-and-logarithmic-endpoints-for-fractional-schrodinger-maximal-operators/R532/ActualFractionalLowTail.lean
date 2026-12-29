module
public import R532.ActualFractionalLowBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- True low-frequency tail away from zero, derived from the endpoint
terms and the differentiated reciprocal in the actual nonstationary
identity. The exponent h is chosen freely above the integrable cutoff. -/
theorem actualFullOscillation_low_tail {α δ s ε C N lam a b h:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hC:0<C)(hN:1≤N)(hlam:0<lam)
    (ha:0<a)(hab:a≤b)(hb:b≤3/4)(hh:0<h)(hExp:s+ε+α≤1+h)(γ κ τ:ℝ)
    (hBound:∀y∈Icc a b,actualBesselWeight s γ κ τ N y≤C*y^(-s-ε)):
    let c:=actualFullFracLow α
    let D:=|s|+|γ|+|κ|+|τ|
    ‖∫y in a..b,actualFullOscillation α δ s γ κ τ N lam y‖≤
      (2*C/c+(C*D/c+C*(α*(1-α))/c^2)/h)/lam*a^(-h):=by
  let c:=actualFullFracLow α
  let D:=|s|+|γ|+|κ|+|τ|
  let v:=actualBesselWeight s γ κ τ N
  let u:=fun y=>lam*actualFullFracSlope α δ y
  let du:=fun y=>lam*actualFullFracCurvature α y
  let f:=fun y=>lam*actualFullFracPhase α δ y
  have hc:0<c:=actualFullFracLow_pos hα hα1
  have hD:0≤D:=by dsimp[D];positivity
  have hU(y)(hy:y∈Icc a b):0<u y:=by
    have hy0:=ha.trans_le hy.1
    have H:=actualFullFracSlope_low hα hα1 hy0 (hy.2.trans hb) hδ
    exact mul_pos hlam ((mul_pos hc (Real.rpow_pos_of_pos hy0 _)).trans_le H)
  have hUCont:ContinuousOn u (Icc a b):=continuousOn_const.mul (actualFullFracSlope_continuousOn α δ ha)
  have hdUCont:ContinuousOn du (Icc a b):=continuousOn_const.mul (actualFullFracCurvature_continuousOn α ha)
  have hFCont:ContinuousOn f (Icc a b):=(continuous_const.mul (actualFullFracPhase_continuous hα δ)).continuousOn
  have hV:ContDiff ℝ 1 v:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have HI:=actualOscillation_IBP_boundary_norm hab f u du hFCont hUCont hdUCont
    (fun y hy=>(actualFullFracPhase_hasDeriv α δ (ha.trans_le hy.1)).const_mul lam)
    (fun y hy=>(actualFullFracSlope_hasDeriv α δ (ha.trans_le hy.1)).const_mul lam)
    (fun y hy=>(hU y hy).ne') (fun y=>(v y:ℂ)) (fun y=>((deriv v y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous_deriv_one.continuousOn)
    (fun y _=>(hV.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  let E:=C*D/(lam*c)+C*(α*(1-α))/(lam*c^2)
  have hE:0≤E:=by dsimp[E];positivity
  have hPoint(y)(hy:y∈Icc a b):
      v y/|u y|≤C/(lam*c)*y^(-h) ∧
      |deriv v y|/|u y|+v y*|du y|/|u y|^2≤E*y^(-1-h):=by
    have hy0:=ha.trans_le hy.1
    have hy1:=hy.2.trans hb
    have hy2:y≤1:=hy1.trans (by norm_num)
    have H:=actualFullOscillation_low_quotient hα hα1 hδ hC hN hlam hy0 hy1 γ κ τ (hBound y hy)
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hy0 hy2 (by linarith)) (by positivity)),
      H.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hy0 hy2 (by linarith)) hE)⟩
  let e:ℝ→ℝ:=fun y=>|deriv v y|/|u y|+v y*|du y|/|u y|^2
  have hEC:ContinuousOn e (Icc a b):=
    (hV.continuous_deriv_one.abs.continuousOn.div hUCont.abs
      (fun y hy=>abs_ne_zero.mpr (hU y hy).ne')).add
    ((hV.continuous.continuousOn.mul hdUCont.abs).div (hUCont.abs.pow 2)
      (fun y hy=>pow_ne_zero _ (abs_ne_zero.mpr (hU y hy).ne')))
  have hInt:(∫y in a..b,e y)≤E/h*a^(-h):=by
    have H:=intervalIntegral.integral_mono_on (μ:=volume) hab (hEC.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (actualRpow_continuousOn_positive ha (-1-h))).intervalIntegrable_of_Icc hab)
      (fun y hy=>(hPoint y hy).2)
    change (∫y in a..b,e y)≤∫y in a..b,E*y^(-1-h) at H
    rw [intervalIntegral.integral_const_mul] at H
    have hP:∫y in a..b,y^(-1-h)=(b^(-h)-a^(-h))/(-h):=by
      rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hab];exact fun z=>not_le_of_gt ha z.1⟩),
        show -1-h+1= -h by ring]
    rw [hP,div_neg,←neg_div] at H
    calc
      _ ≤ E*(a^(-h)/h):=H.trans (mul_le_mul_of_nonneg_left
        ((div_le_div_iff_of_pos_right hh).2 (by linarith [Real.rpow_nonneg (ha.le.trans hab) (-h)])) hE)
      _ = _:=by ring
  have hA: v a/|u a|≤C/(lam*c)*a^(-h):=(hPoint a ⟨le_rfl,hab⟩).1
  have hB: v b/|u b|≤C/(lam*c)*a^(-h):=(hPoint b ⟨hab,le_rfl⟩).1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab (neg_nonpos.mpr hh.le)) (by positivity))
  simp only [Complex.norm_real,Real.norm_eq_abs] at HI
  rw [abs_of_pos (show 0<v a from actualBesselWeight_pos s γ κ τ N a),
    abs_of_pos (show 0<v b from actualBesselWeight_pos s γ κ τ N b)] at HI
  have hEeq:(∫x in a..b,|deriv v x|/|u x|+|v x| *|du x|/|u x|^2)=∫x in a..b,e x:=by
    apply intervalIntegral.integral_congr
    intro x hx
    change |deriv v x|/|u x|+|v x| *|du x|/|u x|^2=e x
    rw [abs_of_pos (show 0<v x from actualBesselWeight_pos s γ κ τ N x)]
  rw [hEeq] at HI
  change ‖∫y in a..b,(v y:ℂ)*actualPhaseExp f y‖≤_
  refine HI.trans ?_
  calc
    _ ≤ C/(lam*c)*a^(-h)+C/(lam*c)*a^(-h)+E/h*a^(-h):=add_le_add (add_le_add hB hA) hInt
    _ = _:=by
      change _=(2*C/c+(C*D/c+C*(α*(1-α))/c^2)/h)/lam*a^(-h)
      dsimp only [E]
      field_simp [hlam.ne',hc.ne',hh.ne'] <;> ring

end
end R532
