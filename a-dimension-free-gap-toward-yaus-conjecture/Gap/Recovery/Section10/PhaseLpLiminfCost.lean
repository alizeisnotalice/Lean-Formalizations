module
public import Gap.Recovery.Section10.PhaseDyadicGradientLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving
open scoped ENNReal Topology

theorem phase_lp_liminf_cost {X E:Type*}[MeasurableSpace X]
    [NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
    {μ:Measure X}{v:ℕ→Lp E 2 μ}{u:Lp E 2 μ}
    (hv:Tendsto v atTop (𝓝 u))
    {q:X→E→ℝ≥0∞}(hq:∀x,Continuous (q x))
    (hm:∀m,AEMeasurable (fun x=>q x (v m x)) μ):
    (∫⁻x,q x (u x)∂μ)≤liminf (fun m=>∫⁻x,q x (v m x)∂μ) atTop:=by
  obtain ⟨a,ha⟩:∃ a:ℕ→ℕ,Tendsto (fun m=>∫⁻x,q x (v (a m) x)∂μ) atTop
      (𝓝 (liminf (fun m=>∫⁻x,q x (v m x)∂μ) atTop))∧Tendsto a atTop atTop:=exists_seq_tendsto_liminf
  obtain ⟨b,hb,hB⟩:=(tendstoInMeasure_of_tendsto_Lp (hv.comp ha.2)).exists_seq_tendsto_ae
  calc
    _≤∫⁻x,liminf (fun m=>q x (v (a (b m)) x)) atTop∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hB] with x hx
      exact ((hq x).continuousAt.tendsto.comp hx).liminf_eq.ge
    _≤liminf (fun m=>∫⁻x,q x (v (a (b m)) x)∂μ) atTop:=lintegral_liminf_le' (fun m=>hm _)
    _=_:=(ha.1.comp hb.tendsto_atTop).liminf_eq

end YauGap.Recovery
