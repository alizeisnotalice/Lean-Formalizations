module
public import Gap.Recovery.Section10.ActualPhaseP30ComponentField
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

theorem phase_P30_stress_three {n:ℕ}{A:End n}
    (hSym:∀u v,⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)(hPos:∀u,0≤⟪A u,u⟫_ℝ)
    (u v w:Amb n):
    ⟪A (u-v+w),u-v+w⟫_ℝ≤3*(⟪A u,u⟫_ℝ+⟪A v,v⟫_ℝ+⟪A w,w⟫_ℝ):=by
  have hCross(a b:Amb n):⟪A a,b⟫_ℝ=⟪A b,a⟫_ℝ:=(hSym a b).trans (real_inner_comm _ _)
  have h1:=hPos (u+v)
  have h2:=hPos (u-w)
  have h3:=hPos (v+w)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,hCross u v,hCross u w,hCross v w]

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
def phaseDifferenceD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  S.phaseChiD φ ℓ i t x-S.phaseThetaD φ ℓ i t x+S.phaseRemovedD φ ℓ i t x

theorem phaseDifferenceD_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.phaseDifferenceD φ ℓ i)):=by
  obtain ⟨h1,h2,h3⟩:=S.phase_P30_component_measurable hφ ℓ i hi
  exact (h1.sub h2).add h3

theorem phaseDifferenceD_zero {φ:ℝ→ℝ}(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim)
    (hV:S.enlargedValue i t x=0):S.phaseDifferenceD φ ℓ i t x=0:=by
  obtain ⟨h1,h2,h3⟩:=S.phase_P30_component_zero (φ:=φ) ℓ i t x hV
  simp [phaseDifferenceD,h1,h2,h3]

theorem phaseDifferenceD_fisher_point (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):
    ∀ᵐ x∂weighted (I k).ρ,
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseDifferenceD φ ℓ i t) x≤
      3*(weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseChiD φ ℓ i t) x+
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseThetaD φ ℓ i t) x+
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseRemovedD φ ℓ i t) x):=by
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
  let V:=S.enlargedValue i t x
  have hV:0≤V:=by unfold V enlargedValue;rw [←P.phasePsiRoot_sq];positivity
  let u:=S.phaseChiD φ ℓ i t x
  let v:=S.phaseThetaD φ ℓ i t x
  let w:=S.phaseRemovedD φ ℓ i t x
  change ⟪(I k).A x (u-v+w),u-v+w⟫_ℝ/V≤3*(⟪(I k).A x u,u⟫_ℝ/V+⟪(I k).A x v,v⟫_ℝ/V+⟪(I k).A x w,w⟫_ℝ/V)
  refine (div_le_div_of_nonneg_right (phase_P30_stress_three hx.2.1 hx.2.2.1 u v w) hV).trans_eq ?_
  ring
end ActualPhaseSecondMarkerData
end YauGap.Recovery
