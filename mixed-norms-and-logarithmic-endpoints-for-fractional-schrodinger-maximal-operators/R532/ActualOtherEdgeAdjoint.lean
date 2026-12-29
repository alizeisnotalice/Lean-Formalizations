module
public import R532.ActualOtherEdgeWide
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeKernel (α N t x:ℝ):ℂ:=
  ((N/(2*Real.pi):ℝ):ℂ)*∫ξ,actualFractionalIntegrand α otherEdgeWideRoot (N*x) (N^α*t) ξ

def otherEdgeAdj (α N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℂ:=
  ∫y,otherEdgeKernel α N (-T y) (x-y)*g y

theorem otherEdgeAdj_restricted_sup {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃B≥0,∀N>0,∀T:ℝ→ℝ,Measurable T→∀g:ℝ→ℂ,∀E:Set ℝ,MeasurableSet E→
      volume E≠⊤→0<volume.real E→(∀y,‖g y‖≤1)→(∀y∉E,g y=0)→
      ∀x,‖otherEdgeAdj α N T g x‖≤B*Real.sqrt N*Real.sqrt (volume.real E):=by
  obtain ⟨c,C,M,hc,hC,hM,hK⟩:=otherEdge_fractionalTTstar_envelope hα hα1 otherEdgeWideRoot otherEdgeWideRoot_smooth otherEdgeWideRoot_support
  refine ⟨M*(3+actualRemainderConstant 1),by positivity[actualRemainderConstant_pos 1],?_⟩
  intro N hN T hT g E hE hEV hE0 hg hg0 x
  let T':ℝ→ℝ:=fun y=>if y=x then 0 else T y
  have hT':Measurable T':=measurable_const.piecewise (measurableSet_singleton x) hT
  let W:=fun y=>actualQuadraticEnvelope T' (N^(1-α)) c C N 1 x y
  have hW:Measurable W:=actualQuadraticEnvelope_measurable hT' _ _ _ _ _ _
  have hW0(y:ℝ):0≤W y:=actualQuadraticEnvelope_nonneg hN
  have hKer(y:ℝ)(hy:y≠x):‖otherEdgeKernel α N (-T y) (x-y)‖≤Real.sqrt N*M*W y:=by
    have H:=hK N hN T' x y hy.symm
    have he:otherEdgeKernel α N (-T y) (x-y)=(Real.sqrt N:ℂ)*actualFractionalTTstarKernel α N otherEdgeWideRoot T' x y:=by
      unfold otherEdgeKernel actualFractionalTTstarKernel
      have hTime:T' x-T' y= -T y:=by simp[T',hy]
      rw[hTime,←mul_assoc,←Complex.ofReal_mul]
      congr 2
      rw[show Real.sqrt N*(Real.sqrt N/(2*Real.pi))=(Real.sqrt N)^2/(2*Real.pi) by ring,Real.sq_sqrt hN.le,div_eq_mul_inv]
    rw[he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg N)]
    exact (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg N)).trans_eq (by ring)
  have hAE:∀ᵐ y∂volume.restrict E,y≠x:=by
    exact (ae_restrict_of_ae (show ∀ᵐ y∂volume,y≠x from by
      rw[ae_iff];simp))
  have hPoint:∀ᵐ y∂volume,‖otherEdgeKernel α N (-T y) (x-y)*g y‖ₑ≤
      E.indicator (fun y=>ENNReal.ofReal (Real.sqrt N*M*W y)) y:=by
    filter_upwards[show ∀ᵐ y∂volume,y≠x from by rw[ae_iff];simp] with y hy
    rw[←ofReal_norm,norm_mul]
    by_cases h:y∈E
    · rw[indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (norm_nonneg _) (hg y)).trans (hKer y hy))
    · rw[indicator_of_notMem h,hg0 y h,norm_zero,mul_zero,ENNReal.ofReal_zero]
  have H:=actualQuadraticEnvelope_row hT' (a:=N^(1-α)) (c:=c) (C:=C) hN (show 0<(1:ℝ) by norm_num) hE0 x E hE
    (by rw[ofReal_measureReal hEV])
  have HP:‖otherEdgeAdj α N T g x‖ₑ≤ENNReal.ofReal ((M*(3+actualRemainderConstant 1))*Real.sqrt N*Real.sqrt (volume.real E)):=by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hPoint).trans ?_)
    rw[lintegral_indicator hE]
    simp_rw[ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg N) hM)]
    rw[lintegral_const_mul _ hW.ennreal_ofReal]
    refine (mul_le_mul_right H _).trans_eq ?_
    rw[←ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg N) hM)]
    congr 1
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity[actualRemainderConstant_pos 1])).mp (by simpa only[←ofReal_norm] using HP)
end
end R532
