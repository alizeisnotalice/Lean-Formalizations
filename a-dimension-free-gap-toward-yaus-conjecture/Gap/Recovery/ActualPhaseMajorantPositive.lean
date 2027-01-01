module
public import Gap.Recovery.ActualPhaseMajorantCutoff
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000

/-- Positivity of the literal original graph majorant. -/
theorem recovery_selected_majorant_one (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
    (p:∀k,RoundDensityBounds (I k).ρ)(k:ℕ):
    ∀ᵐ x∂round (I k).dim,1≤roundH2Value (recoverySelectedMajorant I r p k) x:=by
  let n:=(I k).dim
  let a:=smoothGraphMap n ⟨r.a k,(r.smooth k).2.1⟩
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let b:=smoothGraphMap n ⟨r.b k,(r.smooth k).2.2.1⟩
  let c₂:=smoothGraphMap n ⟨r.c₂ k,(r.smooth k).2.2.2⟩
  have hab:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.1 (r.smooth k).2.2.1 (fun y hy=>(r.chain k y hy).2.1)
  have hbc:=roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
    (r.smooth k).2.2.1 (r.smooth k).2.2.2 (fun y hy=>(r.chain k y hy).2.2)
  obtain ⟨A,hA⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.1.continuous.continuousOn
  obtain ⟨D,hD⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.2.1.continuous.continuousOn
  obtain ⟨F,hF⟩:=norm_ae_bounded_round (I k).pair.2.2.1.2.1 (r.smooth k).2.2.2.continuous.continuousOn
  let N:=max 0 (max A (max D F))
  have hN:0≤N:=le_max_left _ _
  have ha:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) a x|≤N:=by
    filter_upwards [hA,weightedH2Value_smooth_ae (p k) (r.smooth k).2.1] with x hx hy
    change weightedH2Value (p k) a x=r.a k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_left A _).trans (le_max_right _ _))
  have hb:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) b x|≤N:=by
    filter_upwards [hD,weightedH2Value_smooth_ae (p k) (r.smooth k).2.2.1] with x hx hy
    change weightedH2Value (p k) b x=r.b k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_left D F).trans ((le_max_right A _).trans (le_max_right _ _)))
  have hc₂:∀ᵐx∂weighted (I k).ρ,|weightedH2Value (p k) c₂ x|≤N:=by
    filter_upwards [hF,weightedH2Value_smooth_ae (p k) (r.smooth k).2.2.2] with x hx hy
    change weightedH2Value (p k) c₂ x=r.c₂ k x at hy
    rw [hy,←Real.norm_eq_abs]
    exact hx.trans ((le_max_right D F).trans ((le_max_right A _).trans (le_max_right _ _)))
  exact (actual_majorant_bounded_away_from_zero hn (p k) (I k).pair (r.scale_pos k) a b c₂ ha hb hc₂).mono fun _ hx=>hx.1
end YauGap.Recovery
