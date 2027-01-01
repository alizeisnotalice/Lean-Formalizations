module
public import Gap.Recovery.Section10.ActualPhaseEnlargedHeat
public import Gap.Recovery.Section10.ActualPhaseEnlargedDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- P27 actual positive angular bound on one retained row, using the
genuine P18 mass/Fisher rather than a surrogate phase density. -/
theorem actual_enlarged_P27_row (i:ℕ)(hi:i∈P.indices){t b H A E D:ℝ}
    (ht:t∈Ioc 0 T)(ht₁:t≤1)(hb:b∈Ioc 0 H)(hH:H≤1)(hδH:δ≤H^(49/100:ℝ))
    (hA:0<A)(hSmall:2*A*H^(49/100:ℝ)≤1)(hE:0≤E)(hD:0≤D):
    let n:=(I k).dim
    let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
    let V:=S.second.enlargedValue i t
    let dV:=S.second.enlargedGradient S.ψJets i t
    (∀ᵐx∂round n,positiveHeatPrimitive n (b*t) (fun y=>(I k).ρ y*V y/r.s k) x≤
      ENNReal.ofReal (A*(b^(49/100:ℝ)+δ)))→
    (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dV) Y)^2≤E*roundFieldCost n (b*t) Y)→
    ∀ hv:VolumeHOne V dV,
    (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hv.1.toLp V) (hv.2.1.toLp dV)) Y)^2≤
        D*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
    (r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (b*t) (V ∘ radial n) (V ∘ radial n)≤
      perturbationDefectBudget (r.s k) (normalDefect (I k).ρ (I k).A V) (2*E) (2*D)+
      (2*perturbationFisherConstant*Real.sqrt (2*A))*H^(49/200:ℝ)*
        ((∫x,V x∂weighted (I k).ρ)+(∫x,weakFisherDensity (I k).A V dV x∂weighted (I k).ρ)):=by
  intro n hn V dV hHeat hDiv hv hCurl
  have hvm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  have hVb:∀x,‖x‖=Real.sqrt n→V x∈Icc (0:ℝ) 2:=by
    intro x hx
    have hψ:=activationEnlargement_between K (P.ctx i t x)
    have hF:=(S.second.fields i hi).2.2.2.2.1 (t,x)
    change 0≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2∧activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2≤2
    exact ⟨add_nonneg hψ.1 (sq_nonneg _),by linarith only [hψ.2,(pow_le_one₀ hF.1 hF.2 : (S.second.F i (t,x))^2≤1)]⟩
  have hF:Integrable (weakFisherDensity (I k).A V dV) (weighted (I k).ρ):=
    (S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht).2.1
  have h:=marker_weak_angular_subtime (I k).dim_ge (I k).pair hv hvm (by norm_num:0≤(2:ℝ))
    (r.scale_pos k) ⟨ht.1,ht₁⟩ hb hH (by norm_num:0<(49/100:ℝ)) hδ.le hδH hA hSmall hE hD
    hVb hHeat hF hDiv hCurl
  norm_num at h ⊢
  exact h

end ActualPhaseP18Data
end YauGap.Recovery
