module
public import Gap.Recovery.Section10.ActualPhaseP30ChiBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)
theorem phase_P30_derivative_difference {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):
    S.second.displacementMarkerGradient φ i t x-S.localizedHD φ ℓ i t x=
      S.second.phaseChiD φ ℓ i t x-S.second.phaseThetaD φ ℓ i t x+S.second.phaseRemovedD φ ℓ i t x:=by
  unfold ActualPhaseSecondMarkerData.displacementMarkerGradient localizedHD
    ActualPhaseSecondMarkerData.phaseChiD ActualPhaseSecondMarkerData.phaseThetaD ActualPhaseSecondMarkerData.phaseRemovedD
  rw [round_gradient_chain ((P.list.f_smooth i).differentiable (by simp)) (hφ.differentiable (by simp))]
  module
end ActualPhaseP18Data

/-- Weighted stress Young inequality with the same V from P27/P29 and
nonzero derivative supported where V>0.  This permits an outer integral
without inventing joint measurability of the primitive's representatives. -/
theorem phase_P30_weighted_young {n:ℕ}{A:End n}
    (hSym:∀u v,⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)(hPos:∀u,0≤⟪A u,u⟫_ℝ)
    {V β:ℝ}(hV:0≤V)(hβ:0<β)(u v:Amb n)(hZ:V=0→u=0):
    |⟪A u,v⟫_ℝ|≤ (β*(V*⟪A v,v⟫_ℝ)+⟪A u,u⟫_ℝ/V/β)/2:=by
  by_cases hv:V=0
  · simp [hZ hv,hv]
  · have hVp:0<V:=lt_of_le_of_ne hV (Ne.symm hv)
    let a:=Real.sqrt (β*V*⟪A v,v⟫_ℝ)
    let b:=Real.sqrt (⟪A u,u⟫_ℝ/(V*β))
    have ha:0≤a:=Real.sqrt_nonneg _
    have hb:0≤b:=Real.sqrt_nonneg _
    have ha2:a^2=β*V*⟪A v,v⟫_ℝ:=Real.sq_sqrt (mul_nonneg (mul_nonneg hβ.le hV) (hPos _))
    have hb2:b^2=⟪A u,u⟫_ℝ/(V*β):=Real.sq_sqrt (div_nonneg (hPos _) (mul_nonneg hV hβ.le))
    have hProduct:a*b=Real.sqrt ⟪A u,u⟫_ℝ*Real.sqrt ⟪A v,v⟫_ℝ:=by
      rw [←Real.sqrt_mul (mul_nonneg (mul_nonneg hβ.le hV) (hPos _))]
      rw [←Real.sqrt_mul (hPos u)]
      congr 1
      field_simp [hVp.ne',hβ.ne']
      <;> ring
    have hC:|⟪A u,v⟫_ℝ|≤a*b:=by rw [hProduct];exact stress_inner_abs_le_sqrt hSym hPos u v
    have hY:a*b≤(a^2+b^2)/2:=by nlinarith [sq_nonneg (a-b)]
    refine hC.trans (hY.trans_eq ?_)
    rw [ha2,hb2,div_mul_eq_div_div]
    ring
end YauGap.Recovery
