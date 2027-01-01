module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryFisherSum
public import Gap.Recovery.Section10.ActualPhaseShortMultiplier
public import Gap.Endpoint.PhaseLocalNormalDefect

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

/-- The physical leading derivative has precisely the same support as
the true nonoscillatory marker, and vanishes at zero obstacle weight. -/
theorem nonoscD₀_support (hj:j∈Finset.Icc 2 J)(hK:0<K)(i:ℕ)(hi:i∈P.indices)
    {t:ℝ}(ht:t∈Ioc 0 T)
    (hξ:∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→nonoscRatio (P:=P) i t x=0):
    (∀ᵐx∂round (I k).dim,P.sec10Psi i t x=0→S.nonoscD₀ i t x=0)∧
    (∀ᵐx∂weighted (I k).ρ,x∉centralBand (1/8) 16 (r.s k) (P.Q i).scale t→S.nonoscD₀ i t x=0)∧
    (∀ᵐx∂weighted (I k).ρ,(P.Q i).weight x=0→S.nonoscD₀ i t x=0):=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hm:=S.nonoscMarker_jet i hi ht
  have hmm:Measurable (nonoscMarker (P:=P) i t):=by
    unfold nonoscMarker
    exact (P.sec10Psi_measurable i t).add (((activationWeight_smooth K).continuous.measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i))).pow_const 2)
  have hDm:=volumeHOne_gradient_zero_on_value_zero hn hm hmm
  have hB:=nonoscMarker_bounds (P:=P) hK i t
  have hZ:∀ᵐx∂round n,P.sec10Psi i t x=0→S.nonoscD₀ i t x=0:=by
    filter_upwards [hDm,hξ] with x hx hξ hz
    have hm0:nonoscMarker (P:=P) i t x=0:=le_antisymm ((hB x).2.trans_eq (by rw [hz,mul_zero])) (hB x).1
    unfold nonoscD₀
    rw [hx hm0,hξ hz,zero_smul,sub_zero]
  have hAC:=Measure.absolutelyContinuous_of_le_smul (p k).weighted_le
  refine ⟨hZ,?_,?_⟩
  · filter_upwards [hAC.ae_le hZ] with x hx hb
    apply hx
    by_contra he
    exact hb (P.sec10Psi_support hj hK i hi t x he).1
  · filter_upwards [hAC.ae_le hZ] with x hx hw
    apply hx
    by_contra he
    have h:0<c j*(1/4:ℝ)^4:=mul_pos (hc j) (by norm_num)
    exact (not_le_of_gt h) ((P.sec10Psi_support hj hK i hi t x he).2.trans_eq hw)

/-- Literal d₀=f dξ is tangent, square integrable, with no unsupported
choice of time representatives. -/
theorem nonoscD₀_tangent_memLp (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
    {N:ℝ}(hξB:∀ᵐx∂round (I k).dim,|nonoscRatio (P:=P) i t x|≤N)
    (hξ:VolumeHOne (nonoscRatio (P:=P) i t) (S.nonoscRatioGradient i t))
    (hGrad:∀ᵐx∂round (I k).dim,S.nonoscD₀ i t x=P.list.f i x • S.nonoscRatioGradient i t x):
    MemLp (S.nonoscD₀ i t) 2 (round (I k).dim)∧
      ∀ᵐx∂round (I k).dim,⟪S.nonoscD₀ i t x,x⟫_ℝ=0:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hm:=S.nonoscMarker_jet i hi ht
  have hf:MemLp (gradS (P.list.f i)) 2 (round n):=memLp_roundSupport (round_support n)
    (contDiff_gradS (P.list.f_smooth i)).continuous
  have hRatio:Measurable (nonoscRatio (P:=P) i t):=Measurable.of_uncurry_left (nonoscRatio_measurable (P:=P) i)
  refine ⟨hm.2.1.sub (memLp_round_bdd_smul hRatio.aestronglyMeasurable hf hξB),?_⟩
  filter_upwards [hGrad,volumeHOne_gradient_tangent hn hξ] with x hx hy
  rw [hx,real_inner_smul_left,hy,mul_zero]

end ActualPhaseP18Data
end YauGap.Recovery
