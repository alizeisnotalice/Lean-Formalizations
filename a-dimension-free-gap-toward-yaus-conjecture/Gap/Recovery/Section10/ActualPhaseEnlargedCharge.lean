module
public import Gap.Recovery.Section10.ActualPhaseChargeCongruence
public import Gap.Recovery.Section10.ActualPhaseResidualDual
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryDual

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

/-- The literal nonoscillatory marker plus the true second-marker correction
is the jointly Borel physical enlarged V and its unique weak first jet. -/
theorem enlarged_charge_ae (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    let n:=(I k).dim
    let U:=S.second.domain i t
    let w:=P.sec10w i t
    let dw:=S.wJets.d i t
    let m:=roundH2Value U+w
    let dm:=roundH2Gradient U+dw
    let e:=roundH2Value U-w
    let de:=roundH2Gradient U-dw
    let q:=m*e
    let dq x:=e x • dm x+m x • de x
    VolumeHOne q dq →
    (nonoscMarker (P:=P) i t+q)=ᵐ[round n] S.second.enlargedValue i t∧
    (S.nonoscGradient i t+dq)=ᵐ[round n] S.second.enlargedGradient S.ψJets i t:=by
  intro n U w dw m dm e de q dq hq
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hV:VolumeHOne (S.second.enlargedValue i t) (S.second.enlargedGradient S.ψJets i t):=
    (S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht).1
  have he:(nonoscMarker (P:=P) i t+q)=ᵐ[round n] S.second.enlargedValue i t:=by
    filter_upwards [(S.second.fields i hi).2.2.2.2.2.2.2 t |>.1] with x hx
    change P.sec10Psi i t x+(w x)^2+(roundH2Value U x+w x)*(roundH2Value U x-w x)=
      P.sec10Psi i t x+(S.second.F i (t,x))^2
    change roundH2Value U x=S.second.F i (t,x) at hx
    rw [hx]
    ring
  have hu:=volumeHOne_add (S.nonoscMarker_jet i hi ht) hq
  have hu':VolumeHOne (S.second.enlargedValue i t) (S.nonoscGradient i t+dq):=
    volumeHOne_congr_ae hu he EventuallyEq.rfl
  exact ⟨he,recovery_volumeHOne_gradient_unique hn hu' hV⟩

end ActualPhaseP18Data
end YauGap.Recovery
