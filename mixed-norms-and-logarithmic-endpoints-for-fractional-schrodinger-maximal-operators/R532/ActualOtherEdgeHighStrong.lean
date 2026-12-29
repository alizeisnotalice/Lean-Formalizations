module
public import R532.ActualOtherEdgeHighFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.OtherEdge R532.CFJLZ36
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem otherEdge_input_power {s p:ℝ}(hs:0<s)(hp:1<p)(hp2:p<2):
    ∃K:ℝ≥0∞,K≠⊤∧∀n:ℕ,∀g:LinePacket,
      (∫⁻x,ENNReal.ofReal (otherEdgeInputMagnitude (otherEdgeLPIndices n) (otherEdgeIndexedInput s g) x)^p)≤K*(∫⁻x,‖g x‖ₑ^p):=by
  obtain ⟨C,hC,H⟩:=weightedLP_Schwartz_actual hs hp hp2
  have hp0:0<p:=by linarith
  refine ⟨(ENNReal.ofReal C)^p,ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top,?_⟩
  intro n g
  have B:=H (otherEdgeNatIndices n) g
  simp_rw [←otherEdgeInputMagnitude_eq] at B
  let F:=otherEdgeInputMagnitude (otherEdgeLPIndices n) (otherEdgeIndexedInput s g)
  have hF:Measurable F:=otherEdgeInputMagnitude_measurable _ _
  change eLpNorm F (ENNReal.ofReal p) volume≤_ at B
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at B
  have H':=ENNReal.rpow_le_rpow B hp0.le
  rw [←ENNReal.rpow_mul,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp,ENNReal.rpow_one,ENNReal.rpow_one] at H'
  have he(x:ℝ):‖F x‖ₑ=ENNReal.ofReal (F x):=by rw [←ofReal_norm,Real.norm_of_nonneg (show 0≤ F x from Real.sqrt_nonneg _)]
  simpa only [F,he] using H'

theorem otherEdge_high_strong_power {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2):
    ∃K:ℝ≥0∞,K≠⊤∧∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀f:LinePacket,
      (∫⁻x,‖otherEdgeHighOutput α (1/(2*p)) T f x‖ₑ^(2*p))≤K*(∫⁻x,‖f x‖ₑ^p)^2:=by
  let s:=1/(2*p)
  have hp0:0<p:=by linarith
  have hs:0<s:=by unfold s;positivity
  have hs4:1/4<s:=by unfold s;apply (lt_div_iff₀ (by positivity)).2;linarith
  have hs2:s<1/2:=by unfold s;apply (div_lt_iff₀ (by positivity)).2;linarith
  have hq:1/s=2*p:=by unfold s;field_simp
  have hpEq:1/(2*s)=p:=by unfold s;field_simp
  obtain ⟨D,hD,hEnergy⟩:=otherEdge_restricted_energy_actual hα hα1
  obtain ⟨C,hC,H⟩:=otherEdge_finiteStrong_actual hα hα1 hs4 hs2 hD hEnergy
  obtain ⟨L,hL,HLP⟩:=otherEdge_input_power hs hp hp2
  refine ⟨ENNReal.ofReal C*L^2,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hL),?_⟩
  intro T hT hTb f
  have hPart(n:ℕ):(∫⁻x,‖otherEdgeHighPartial α s T f n x‖ₑ^(2*p))≤
      (ENNReal.ofReal C*L^2)*(∫⁻x,‖f x‖ₑ^p)^2:=by
    have B:=H (otherEdgeLPIndices n) (otherEdgeLPIndices_nonneg n) T hT hTb (otherEdgeIndexedInput s f)
    simp_rw [hq,hpEq,otherEdgeFinite_eq_highPartial hs.le α T f n] at B
    refine B.trans ?_
    have HL:=pow_le_pow_left' (HLP n f) 2
    exact (mul_le_mul_of_nonneg_left HL (by positivity)).trans_eq (by rw [mul_pow];ring)
  have hLim(x:ℝ):Tendsto (fun n:ℕ=>‖otherEdgeHighPartial α s T f n x‖ₑ^(2*p)) atTop
      (𝓝 (‖otherEdgeHighOutput α s T f x‖ₑ^(2*p))):=
    ((ENNReal.continuous_rpow_const (y:=2*p)).tendsto _).comp (otherEdgeHigh_limit hs.le α T f x).eNorm
  have B:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(otherEdge_highPartial_measurable hs.le α T hT f n).eNorm.pow_const (2*p))
  simp_rw [fun x=>(hLim x).liminf_eq] at B
  exact B.trans (liminf_le_of_frequently_le' (Frequently.of_forall hPart))

end
end R532
