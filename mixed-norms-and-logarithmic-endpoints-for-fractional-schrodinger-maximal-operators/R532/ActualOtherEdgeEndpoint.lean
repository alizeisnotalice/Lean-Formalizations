module
public import R532.ActualOtherEdgeHighStrong
public import R532.ActualOtherEdgeLowPhysical
public import R532.ActualDiagonalCriticalEndpoint
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.OtherEdge R532.CFJLZ36
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem otherEdge_linearized_power {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2):
    ∃K:ℝ≥0∞,K≠⊤∧∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖actualEndpointMultiplier α (1/(2*p)) 0 0 0 (T x) x g‖ₑ^(2*p))≤K*(∫⁻x,‖g x‖ₑ^p)^2:=by
  let s:=1/(2*p)
  have hp0:0<p:=by linarith
  have hq:0<2*p:=by positivity
  have hs:0<s:=by unfold s;positivity
  obtain ⟨H,hH,hHigh⟩:=otherEdge_high_strong_power hα hα1 hp hp2
  obtain ⟨L,hL,hLow⟩:=otherEdge_low_strong_power hα hα1 hs hp
  let K:ℝ≥0∞:=(2:ℝ≥0∞)^(2*p)*(H+L)
  refine ⟨K,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)) (ENNReal.add_ne_top.mpr ⟨hH,hL⟩),?_⟩
  intro T hT hTb g
  have hHi:=otherEdgeHighOutput_measurable hs.le α T hT g
  have hLo:=otherEdgeLowOutput_measurable hα hs T hT g
  let A:=fun x=>‖otherEdgeHighOutput α s T g x‖ₑ^(2*p)
  let B:=fun x=>‖otherEdgeLowOutput α s T g x‖ₑ^(2*p)
  have hPoint(x:ℝ):‖actualEndpointMultiplier α s 0 0 0 (T x) x g‖ₑ^(2*p)≤(2:ℝ≥0∞)^(2*p)*(A x+B x):=by
    rw [otherEdge_split hs.le α T g x]
    let a:=‖otherEdgeHighOutput α s T g x‖ₑ
    let b:=‖otherEdgeLowOutput α s T g x‖ₑ
    refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hq.le).trans ?_
    change (a+b)^(2*p)≤(2:ℝ≥0∞)^(2*p)*(a^(2*p)+b^(2*p))
    rcases le_total a b with hab|hba
    · have H':a+b≤2*b:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hq.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hq.le];gcongr;exact le_add_self)
    · have H':a+b≤2*a:=by rw[two_mul];gcongr
      exact (ENNReal.rpow_le_rpow H' hq.le).trans (by rw[ENNReal.mul_rpow_of_nonneg _ _ hq.le];gcongr;exact le_self_add)
  calc
    _≤∫⁻x,(2:ℝ≥0∞)^(2*p)*(A x+B x):=lintegral_mono hPoint
    _=(2:ℝ≥0∞)^(2*p)*((∫⁻x,A x)+(∫⁻x,B x)):=by
      have hA:Measurable A:=hHi.eNorm.pow_const (2*p)
      have hB:Measurable B:=hLo.eNorm.pow_const (2*p)
      have hAB:Measurable (fun x=>A x+B x):=hA.add hB
      rw [lintegral_const_mul _ hAB,lintegral_add_left hA]
    _≤(2:ℝ≥0∞)^(2*p)*(H*(∫⁻x,‖g x‖ₑ^p)^2+L*(∫⁻x,‖g x‖ₑ^p)^2):=
      mul_le_mul_right (add_le_add (hHigh T hT hTb g) (hLow T hT hTb g)) _
    _=_:=by unfold K;ring

theorem otherEdge_maximal_power {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:LinePacket,
      (∫⁻x,(actualEndpointMaximal α (1/(2*p)) 0 0 0 g x)^(2*p))≤K*(∫⁻x,‖g x‖ₑ^p)^2:=by
  obtain ⟨K,hK,hBound⟩:=otherEdge_linearized_power hα hα1 hp hp2
  refine ⟨K,hK,?_⟩
  intro g
  let s:=1/(2*p)
  have hs:0<s:=by unfold s;positivity
  have hq:0<2*p:=by positivity
  let Φ:=fun t x=>actualEndpointMultiplier α s 0 0 0 t x g
  have hΦ:Continuous (fun z:ℝ×ℝ=>Φ z.1 z.2):=actualEndpoint_multiplier_continuous hα hs 0 0 0 g
  let B:=1*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  change (∫⁻x,(actualRationalMax Φ x)^(2*p))≤_
  refine actualRationalMax_strong_power hq Φ hΦ (B:=B) ?_ ?_
  · intro t x ht
    have H:=actualCrossingCutoffMultiplier_bound hα hs (fun _=>1) continuous_const (B:=1) (by norm_num)
      (fun ξ=>by rw [norm_one]) t x g
    have he:Φ t x=actualCrossingCutoffMultiplier α s (fun _=>1) t x g:=by
      unfold Φ actualEndpointMultiplier actualCrossingCutoffMultiplier
      simp only [one_mul]
    rwa [he]
  · intro T hT ht
    exact hBound T hT ht g

theorem otherEdge_strong {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p)(hp2:p<2):
    ∃C:ℝ,0<C∧∀g:LinePacket,
      eLpNorm (actualEndpointMaximal α (1/(2*p)) 0 0 0 g) (ENNReal.ofReal (2*p)) volume≤
      ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  have hp0:0<p:=by linarith
  apply actualMaximal_strong_of_power hα (by positivity) hp0 (by positivity)
  obtain ⟨K,hK,H⟩:=otherEdge_maximal_power hα hα1 hp hp2
  refine ⟨K,hK,?_⟩
  intro g
  rw [show (2*p)/p=2 by field_simp]
  rw [ENNReal.rpow_two]
  exact H g
end
end R532
