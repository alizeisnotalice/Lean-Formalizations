module
public import Gap.Recovery.ActualPhaseP31BeforeAnnulus

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_M20_before_annulus_trace (B : Transport.Range S c C T)
    {r : ℝ} (hr : r∈Ioc 0 1) {Y : ℝ→Amb n→E}
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb : centralSource S c C T Y) (hi : sourceCost S T Y≠⊤)
    (a : ℝ→ℝ) (ha : ∀t∈Ioc 0 T,0<a t∧a t≤r*t) :
    (∫⁻ t,∫⁻ x,‖s⁻¹ • (∫ z in a t..r*t,∫ y,kernel n z x y•Y t y∂weighted ρ)‖ₑ^2∂S.law∂logTime T)≤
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
  have hh:=actual_M20_before_annulus_trace_at B ht hr (ha t ht).1 (ha t ht).2
      (hv.comp_measurable (measurable_const.prodMk measurable_id)) hFin hRep
  simpa only [Function.comp_apply,id_eq] using hh

end YauGap.Recovery
