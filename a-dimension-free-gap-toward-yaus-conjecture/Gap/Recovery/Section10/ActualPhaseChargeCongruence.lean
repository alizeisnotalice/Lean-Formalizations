module
public import Gap.Endpoint.WeakChargeSum

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- Weak current, normal defect, and curl are unchanged by replacing
first jets with the corresponding almost-everywhere Borel representatives. -/
theorem weak_charge_congruence {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(h:SmoothPair ρ A)
    {u v:Amb n→ℝ}{du dv:Amb n→Amb n}(hu:VolumeHOne u du)(hv:VolumeHOne v dv)
    (he:u=ᵐ[round n]v)(hd:du=ᵐ[round n]dv):
    normalDefect ρ A u=normalDefect ρ A v ∧
    (∀Y:Amb n→Amb n,roundVectorPair n (weakChargeCurrent ρ A du) Y=
      roundVectorPair n (weakChargeCurrent ρ A dv) Y)∧
    weakAnnulusNormalCurl hn h (hu.1.toLp u) (hu.2.1.toLp du)=
      weakAnnulusNormalCurl hn h (hv.1.toLp v) (hv.2.1.toLp dv):=by
  refine ⟨?_,?_,?_⟩
  · unfold normalDefect
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · intro Y
    unfold roundVectorPair weakChargeCurrent
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx]
  · rw [hu.1.toLp_congr hv.1 he,hu.2.1.toLp_congr hv.2.1 hd]

end YauGap.Recovery
