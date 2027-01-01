module
public import Gap.Paper.FixedRankWeakPositiveTrace

@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set InnerProductSpace Geometry Moving Selection Recovery Endpoint Heat
open scoped ContDiff Topology ENNReal InnerProductSpace
variable {n rank:ℕ}{R:Type*}[MeasurableSpace R]

/-- M37 added with arbitrary nonnegative outer weights and arbitrary positive
time law, allowing the time l and the actual tensor field to vary. No
cardinality factor, no pointwise heat bound, and the same constant. -/
theorem lemma_9_3_fixedRank_time_aggregate (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s:ℝ}(hs:0<s)
    (μ:Measure R)(m l q:R→ℝ)(V:R→Amb n→ℝ)(Y:R→Amb n→FixedRank n rank)
    (g:R→Amb n→PiLp 2 (fun _ : Fin (n+2)=>FixedRank n rank))
    (hData:∀ᵐt∂μ,0≤m t ∧ 0<l t ∧ 0≤q t ∧
      Integrable (V t) (weighted ρ) ∧ (0≤ᵐ[weighted ρ] V t) ∧
      (∀ᵐx∂round n,positiveHeatPrimitive n (l t) (ρ*V t) x≤ENNReal.ofReal (s*q t)) ∧
      VolumeFixedRankCovariantHOne (Y t) (g t)):
    (∫⁻t,ENNReal.ofReal (m t*(∫x,V t x*‖Y t x‖^2∂weighted ρ))∂μ)≤
      ∫⁻t,ENNReal.ofReal (m t*(s*q t/(1-Real.exp (-1))*
        (∫x,(l t)⁻¹*‖Y t x‖^2+‖g t x‖^2∂round n)))∂μ:=by
  apply lintegral_mono_ae
  filter_upwards [hData] with t ht
  obtain ⟨hm,hl,hq,hV,hV₀,hHeat,hY⟩:=ht
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (lemma_9_3_fixedRank_intrinsic hn p pair hs hl hq hV hV₀ hHeat hY).2 hm)
end YauGap.Paper
