module
public import Gap.Core.Transport.Representative
public import Gap.Core.Transport.CutMeasure

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1200000 in
/-- The before-time trace estimate of M20. No log-time mixing of the
transported fields is taken on its left-hand side. -/
theorem actual_M20_before_trace_at (B : Transport.Range S c C T)
    {t r : ℝ} (ht : t∈Ioc 0 T) (hr : r∈Ioc 0 1)
    {Y v : Amb n→E} (hv : StronglyMeasurable v)
    (hi : (∫⁻ y,‖v y‖ₑ^2 ∂S.law)≠⊤)
    (hy : Y=ᵐ[weighted ρ] supportedSource S c C t v) :
    (∫⁻ x,‖s⁻¹ • integrateHeat (r*t) (weighted ρ) Y x‖ₑ^2 ∂S.law)≤
      ENNReal.ofReal (transportConstant C*r^(2*Comparison.gainExponent))*(∫⁻ y,‖v y‖ₑ^2∂S.law) := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  have hB:=local_schur B ht hr
  have hEq : ∀ᵐ x∂S.law, integrateHeat (r*t) (weighted ρ) Y x =
      Schur.transform S.law (localKernel s c C r S.scale t) v x := by
    filter_upwards [law_support S,hB.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hi]
      with x hx hf
    rw [heat_congr hy]
    exact convert_at S B.hs c C r t hx hv hf
  have hNorm:=normalize_bound (v:=fun x=>Schur.transform S.law (localKernel s c C r S.scale t) v x) (B.hc.trans_le B.hcc) B.hs hr.1
    (by norm_num : (0:ℝ)≤1) (by simpa only [mul_one] using hB.square hv)
  refine le_trans ?_ (by simpa only [mul_one] using hNorm)
  apply lintegral_mono_ae
  filter_upwards [hEq] with x hx
  rw [hx]

set_option maxHeartbeats 1600000 in
theorem actual_M20_before_trace (B : Transport.Range S c C T)
    {r : ℝ} (hr : r∈Ioc 0 1) {Y : ℝ→Amb n→E}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb : centralSource S c C T Y) (hi : sourceCost S T Y≠⊤) :
    (∫⁻ t,∫⁻ x,‖s⁻¹ • integrateHeat (r*t) (weighted ρ) (Y t) x‖ₑ^2∂S.law∂logTime T)≤
      ENNReal.ofReal (transportConstant C*r^(2*Comparison.gainExponent))*sourceCost S T Y := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  obtain ⟨v,hv,hRep,hvCost⟩:=ratio_exists S B.hs hY hb hi
  have hV : (∫⁻ t,∫⁻ y,‖v (t,y)‖ₑ^2∂S.law∂logTime T)=sourceCost S T Y := by
    rw [←lintegral_prod _ (hv.eNorm.pow_const (2:ℕ)).aemeasurable,hvCost]
  have hFin : ∀ᵐ t∂logTime T,(∫⁻ y,‖v (t,y)‖ₑ^2∂S.law)≠⊤ :=
    (ae_lt_top (hv.eNorm.pow_const (2:ℕ)).lintegral_prod_right' (hV.trans_ne hi)).mono fun _ h=>h.ne
  rw [←hV,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Comparison.ae_time T,hRep,hFin] with t ht hRep hFin
  have hh:=actual_M20_before_trace_at B ht hr
      (hv.comp_measurable (measurable_const.prodMk measurable_id)) hFin hRep
  simpa only [Function.comp_apply,id_eq,mul_one,one_mul] using hh

end YauGap.Recovery
