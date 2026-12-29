module
public import R532.ActualMovingGeometric
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def ActualMovingStrong (α s p q:ℝ):Prop:=
  ∃C>0,∀g:SchwartzMap ℝ ℂ,eLpNorm (actualEndpointMaximal α s 0 0 0 g) (ENNReal.ofReal q) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume

def ActualMovingRestrictedMass (α s p q:ℝ):Prop:=
  ∃C:ℝ≥0∞,C≠⊤∧∀g:SchwartzMap ℝ ℂ,∀E:Set ℝ,MeasurableSet E→volume E≠⊤→
    (∫⁻x in E,actualEndpointMaximal α s 0 0 0 g x)≤C*(volume E)^(1-1/q)*eLpNorm g (ENNReal.ofReal p) volume

theorem actualMoving_norm_mass {q:ℝ}(hq:1<q)(F:ℝ→ℝ≥0∞)(hF:Measurable F)(E:Set ℝ):
    (∫⁻x in E,F x)≤(volume E)^(1-1/q)*eLpNorm F (ENNReal.ofReal q) volume:=by
  let r:=q/(q-1)
  have hqr:q.HolderConjugate r:=(Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hqr hF.aemeasurable (aemeasurable_const (b:=(1:ℝ≥0∞)))
  simp only [Pi.mul_apply,mul_one,one_mul,ENNReal.one_rpow,lintegral_const,Measure.restrict_apply_univ] at H
  have hR:(1/r)=1-1/q:=by unfold r;field_simp [show q≠0 by linarith,show q-1≠0 by linarith] <;> ring
  have hq0:0<q:=by linarith
  rw [hR] at H
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  refine H.trans ?_
  rw [mul_comm]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)) _

theorem actualMoving_strong_mass {α S p q:ℝ}(hα:0<α)(hS:0<S)(hq:1<q)
    (H:ActualMovingStrong α S p q):ActualMovingRestrictedMass α S p q:=by
  obtain ⟨C,hC,HC⟩:=H
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro g E hE hEV
  exact (actualMoving_norm_mass hq _ (actualEndpointMaximal_measurable hα hS 0 0 0 g) E).trans
    ((mul_le_mul_right (HC g) _).trans_eq (by ac_rfl))

def actualMovingDyadicMax (α s:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ)(x:ℝ):ℝ≥0∞:=
  actualRationalMax (fun t x=>actualCrossingCutoffMultiplier α s (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)) t x g) x

theorem actualMovingDyadicMax_measurable {α s:ℝ}(hα:0<α)(hs:0<s)(j:ℕ)(g:SchwartzMap ℝ ℂ):
    Measurable (actualMovingDyadicMax α s j g):=by
  apply actualRationalMax_measurable
  apply actualCrossingCutoffMultiplier_continuous hα hs _ (actualCrossingDyadicCutoff_smooth.continuous.comp (continuous_id.div_const _)) 2
  intro ξ
  change ‖actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)‖≤2
  unfold actualCrossingDyadicCutoff
  exact (norm_sub_le _ _).trans (by linarith [actualCrossingLowCutoff_norm (ξ/(2:ℝ)^j),actualCrossingLowCutoff_norm (2*(ξ/(2:ℝ)^j))])

theorem actualMovingDyadicMax_le (α s S:ℝ)(j:ℕ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualMovingDyadicMax α s j g x≤ENNReal.ofReal (((2:ℝ)^j)^(S-s))*actualEndpointMaximal α S 0 0 0 (actualCrossingWeightedPacket (s-S) j g) x:=by
  unfold actualMovingDyadicMax actualRationalMax
  apply iSup_le
  intro t
  dsimp only
  rw [←actualMoving_packet_observe α s S _ x j g,norm_smul,Real.norm_of_nonneg (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (le_iSup (fun r:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α S 0 0 0 (actualEndpointTime (r:ℝ)) x (actualCrossingWeightedPacket (s-S) j g)‖) t) _

theorem actualMovingDyadicMass {α s S p q:ℝ}(hα:0<α)(hS:0<S)(hp:1<p)(hq:1<q)
    (H:ActualMovingStrong α S p q):
    ∃C:ℝ≥0∞,C≠⊤∧∀g:SchwartzMap ℝ ℂ,∀j:ℕ,∀E:Set ℝ,MeasurableSet E→volume E≠⊤→
      (∫⁻x in E,actualMovingDyadicMax α s j g x)≤
      C*ENNReal.ofReal (((2:ℝ)^j)^(S-s))*(volume E)^(1-1/q)*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨C,hC,hM⟩:=actualMoving_strong_mass hα hS hq H
  obtain ⟨D,hD,hP⟩:=actualMoving_packet_norm hp (s-S)
  refine ⟨C*ENNReal.ofReal D,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro g j E hE hEV
  let f:=actualCrossingWeightedPacket (s-S) j g
  calc
    _≤∫⁻x in E,ENNReal.ofReal (((2:ℝ)^j)^(S-s))*actualEndpointMaximal α S 0 0 0 f x:=
      lintegral_mono fun x=>actualMovingDyadicMax_le α s S j g x
    _=ENNReal.ofReal (((2:ℝ)^j)^(S-s))*(∫⁻x in E,actualEndpointMaximal α S 0 0 0 f x):=
      lintegral_const_mul _ (actualEndpointMaximal_measurable hα hS 0 0 0 f)
    _≤ENNReal.ofReal (((2:ℝ)^j)^(S-s))*(C*(volume E)^(1-1/q)*eLpNorm f (ENNReal.ofReal p) volume):=
      mul_le_mul_right (hM f E hE hEV) _
    _≤_:= (mul_le_mul_right (mul_le_mul_right (hP j g) _) _).trans_eq (by ac_rfl)

theorem actualMovingLowMass {α s S p q:ℝ}(hα:0<α)(hS:0<S)(hp:1<p)(hq:1<q)
    (H:ActualMovingStrong α S p q):
    ∃C:ℝ≥0∞,C≠⊤∧∀g:SchwartzMap ℝ ℂ,∀E:Set ℝ,MeasurableSet E→volume E≠⊤→
      (∫⁻x in E,actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g) x)≤
      C*(volume E)^(1-1/q)*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨C,hC,hM⟩:=actualMoving_strong_mass hα hS hq H
  let D:ℝ≥0∞:=∫⁻x,‖actualCrossingLowConvolutionKernel s S x‖ₑ
  have hD:D≠⊤:=(actualCrossingLowConvolutionKernel s S).integrable.hasFiniteIntegral.ne
  refine ⟨C*D,ENNReal.mul_ne_top hC hD,?_⟩
  intro g E hE hEV
  let f:=actualCrossingLowPacket s S g
  have hP:=actualCrossingLowPacket_power hp s S g
  have hp0:0<p:=by linarith
  have H':=ENNReal.rpow_le_rpow hP (by positivity:0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp0.ne'],ENNReal.rpow_one] at H'
  have hNorm:eLpNorm f (ENNReal.ofReal p) volume≤D*eLpNorm g (ENNReal.ofReal p) volume:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
    exact H'
  simp_rw [actualRationalMax,actualCrossingLowMultiplier_crosswalk α s S]
  change (∫⁻x in E,actualEndpointMaximal α S 0 0 0 f x)≤_
  exact (hM f E hE hEV).trans ((mul_le_mul_right hNorm _).trans_eq (by ac_rfl))

end
end R532
