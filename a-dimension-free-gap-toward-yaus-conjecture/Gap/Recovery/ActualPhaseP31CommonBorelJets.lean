module
public import Gap.Recovery.ActualPhaseP31PrimitiveIntegral
public import Gap.Recovery.WeakRecoveryRepresentative
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
theorem actual_P31_common_graph_borel_jets {B:Transport.Range X c C T}
    {f:ℝ→ℝ}(W:ActualP31CommonJet B f)(h:ℝ):
    ∃d:ℝ→Amb n→Amb n,∃H:ℝ→Amb n→End n,
      Measurable (Function.uncurry d) ∧ Measurable (Function.uncurry H) ∧
      (∀ t,d t=ᵐ[round n] roundH2Gradient (actualP31CommonGraph W h t)) ∧
      ∀ t,H t=ᵐ[round n] roundH2Hess (actualP31CommonGraph W h t) :=by
  obtain ⟨d,H,hd,hH,hde,hHe⟩:=closedRecoveryPrimitive_borel_jets hn
    (actualP31CommonCharge_measurable W) (actualP31CommonCharge_memLp W)
    (measurable_const.max (measurable_const.mul measurable_id) : Measurable (fun t:ℝ=>max 0 (h*t)))
    (fun t=>le_max_left 0 (h*t))
  refine ⟨fun t x=>s⁻¹ • d t x,fun t x=>s⁻¹ • H t x,hd.const_smul s⁻¹,hH.const_smul s⁻¹,?_,?_⟩
  · intro t
    let u:=roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) (actualP31CommonChargeLp W t)
    change (fun x=>s⁻¹ • d t x)=ᵐ[round n] roundH2Gradient (s⁻¹ • u)
    rw [map_smul]
    filter_upwards [hde t,Lp.coeFn_smul s⁻¹ (roundH2Gradient u)] with x hx hy
    rw [hy,Pi.smul_apply,hx]
    rfl
  · intro t
    let u:=roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) (actualP31CommonChargeLp W t)
    change (fun x=>s⁻¹ • H t x)=ᵐ[round n] roundH2Hess (s⁻¹ • u)
    rw [map_smul]
    filter_upwards [hHe t,Lp.coeFn_smul s⁻¹ (roundH2Hess u)] with x hx hy
    rw [hy,Pi.smul_apply,hx]
    rfl
end YauGap.Recovery
