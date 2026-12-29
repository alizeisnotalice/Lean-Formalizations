module
public import R532.CFJLZ36.HighWeighted
public import R532.CFJLZ36.WeightedUniform

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact weighted localized estimate (3.17), obtained from the
genuine square estimate (3.14) and the physical near/far rows. -/
theorem weightedHighEnergy_bound {α s σ q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0≤σ)(hq:2<q)
    (hWeak:WeakAdjointSquare α s σ):
    ∃D>0,∀h:ℕ,∀I:Finset ℕ,(∀j∈I,(h:ℝ)≤(j:ℝ)*α)→
      ∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→(∀y,g y≠0→y∈timeCell T h)→
      weightedHighEnergy α s σ q h I T g≤ENNReal.ofReal D*(∫⁻x,ENNReal.ofReal (‖g x‖^q)):=by
  obtain ⟨A,hA,K,hK,hL⟩:=levelEnergy_bound hα hα1 hs hσ hWeak
  let H:=6*q*2^(q-1)/(q-1)
  let D₁:=1+A*((2*K^2+1)*(K^(q-2)/(q-2))+2*(1/((q/2-1)*(q-1-q/2)))/q)
  let D:= (q-2)*D₁*(1+H)
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hH:0<H:=by dsimp[H];positivity [show 0<q-1 by linarith,show 0<q by linarith]
  have hD₁:0<D₁:=by dsimp[D₁];positivity [show 0<q-2 by linarith,show 0<q/2-1 by linarith,show 0<q-1-q/2 by linarith,show 0<q by linarith]
  have hD:0<D:=by dsimp[D];positivity [show 0<q-2 by linarith]
  refine ⟨D,hD,?_⟩
  intro h I hI T hT hTb g hg hInt B hB hb hSupport
  let G:=fun x=>‖g x‖
  let m:=shortInteriorCenteredMax G
  have hm:Measurable m:=shortInteriorCenteredMax_measurable _
  have hm0:∀x,0 ≤ m x:=fun _=>ENNReal.toReal_nonneg
  have HH:=weighted_error_budget_uniform hg.norm (fun _=>norm_nonneg _) hm hm0 hK0 hq hA.le
    (F:=levelEnergy α s σ h I T g) (hL h I hI T hT hTb g hg hInt B hB hb hSupport)
  change _≤ENNReal.ofReal D₁*((∫⁻x,ENNReal.ofReal (G x^q))+(∫⁻x,ENNReal.ofReal (m x^q))) at HH
  rw [weightedHighEnergy_layers hα hq h I hT hg] at HH
  have hMax:=shortInteriorCenteredMax_strong (g:=G) hg.norm hInt.norm (fun _=>norm_nonneg _) (show 1<q by linarith)
  change (∫⁻x,ENNReal.ofReal (m x^q))≤ENNReal.ofReal H*(∫⁻x,ENNReal.ofReal (G x^q)) at hMax
  have HH':=HH.trans (mul_le_mul_right (add_le_add_right hMax _) _)
  have Hp:=mul_le_mul_right HH' (ENNReal.ofReal (q-2))
  rw [←mul_assoc,←ENNReal.ofReal_mul (by linarith:0≤q-2),mul_one_div_cancel (by linarith:q-2≠0),ENNReal.ofReal_one,one_mul] at Hp
  refine Hp.trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by linarith:0≤q-2),←one_add_mul,←mul_assoc,←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) hH.le,←ENNReal.ofReal_mul (by positivity)]

end
end R532.CFJLZ36
