module

public import Gap.Recovery.ActualRecoveryRetainedSelection
public import Gap.Endpoint.CommonRetainedPhaseVolume

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology

variable {I : ℕ→Input}{B : ℝ}{r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal}{Nmin : ℕ→ℕ}{j J k : ℕ}{K T α : ℝ}
  {c : ℕ→ℝ}{hc : ∀ j,0<c j}

namespace RecoveryRetainedSelection

/-- The real cosine component of the exact complex phase in P:29.
The rows, weights, horizon, five-variable marker and normalized f all
come from the one retained selection consumed by the detector. -/
theorem phaseVolume_cos
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hj : j∈Finset.Icc 2 J)(hK : 0<K)
    (H : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
    (freq : ℝ){h : ℝ}(hh : h∈Ioc 0 1):
    let n := (I k).dim
    let hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
    let ρ := (I k).ρ
    let s := r.s k
    let g := fun i t x=>activatedFactor K (P.ctx i t x)*Real.cos (freq*P.list.f i x)
    ∃ U : ℕ→ℝ→RoundDomain n,
      (∀ i∈P.indices,∀ t,∀ ht : t∈Ioc 0 T,
        ∃ h₂ : MemLp (ρ*g i t) 2 (round n),
          let A := h₂.toLp (ρ*g i t)
          roundH2Value (U i t)=s⁻¹ • roundHeatL2Primitive hn (mul_pos hh.1 ht.1).le A∧
          roundH2D n (U i t)=s⁻¹ • (A-roundHeatL2At hn (h*t) A))∧
      (∑ i∈P.indices,P.list.weight i*(∫⁻ t,ENNReal.ofReal
        (s*‖roundH2Gradient (U i t)‖^2) ∂logTime T))≤
        ENNReal.ofReal (4*traceConstant 16*h^(49/100 : ℝ)*(c j*(1/4:ℝ)^4)⁻¹)*P.list.mass:=by
  intro n hn ρ s g
  have hm (i : ℕ) : Measurable (fun x=>Real.cos (freq*P.list.f i x)):=
    Real.continuous_cos.measurable.comp ((P.list.f_smooth i).continuous.measurable.const_mul freq)
  obtain ⟨U,hU,hB⟩:=P.O.retained_phase_volume hj P.indices P.hN
    (weightedH2Value (p k) (recoverySelectedMajorant I r p k)) hK hh P.hPos c hc
    P.hq P.Q P.hQ H (fun i x=>Real.cos (freq*P.list.f i x))
    (fun i _=>hm i) (fun _ _=>Real.abs_cos_le_one _)
  refine ⟨U,hU,?_⟩
  rw [P.list_mass]
  exact hB

/-- The imaginary sine component obeys the identical frequency-free
volume bound, on precisely the same retained physical law. -/
theorem phaseVolume_sin
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hj : j∈Finset.Icc 2 J)(hK : 0<K)
    (H : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
    (freq : ℝ){h : ℝ}(hh : h∈Ioc 0 1):
    let n := (I k).dim
    let hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
    let ρ := (I k).ρ
    let s := r.s k
    let g := fun i t x=>activatedFactor K (P.ctx i t x)*Real.sin (freq*P.list.f i x)
    ∃ U : ℕ→ℝ→RoundDomain n,
      (∀ i∈P.indices,∀ t,∀ ht : t∈Ioc 0 T,
        ∃ h₂ : MemLp (ρ*g i t) 2 (round n),
          let A := h₂.toLp (ρ*g i t)
          roundH2Value (U i t)=s⁻¹ • roundHeatL2Primitive hn (mul_pos hh.1 ht.1).le A∧
          roundH2D n (U i t)=s⁻¹ • (A-roundHeatL2At hn (h*t) A))∧
      (∑ i∈P.indices,P.list.weight i*(∫⁻ t,ENNReal.ofReal
        (s*‖roundH2Gradient (U i t)‖^2) ∂logTime T))≤
        ENNReal.ofReal (4*traceConstant 16*h^(49/100 : ℝ)*(c j*(1/4:ℝ)^4)⁻¹)*P.list.mass:=by
  intro n hn ρ s g
  have hm (i : ℕ) : Measurable (fun x=>Real.sin (freq*P.list.f i x)):=
    Real.continuous_sin.measurable.comp ((P.list.f_smooth i).continuous.measurable.const_mul freq)
  obtain ⟨U,hU,hB⟩:=P.O.retained_phase_volume hj P.indices P.hN
    (weightedH2Value (p k) (recoverySelectedMajorant I r p k)) hK hh P.hPos c hc
    P.hq P.Q P.hQ H (fun i x=>Real.sin (freq*P.list.f i x))
    (fun i _=>hm i) (fun _ _=>Real.abs_sin_le_one _)
  refine ⟨U,hU,?_⟩
  rw [P.list_mass]
  exact hB

end RecoveryRetainedSelection

end YauGap.Recovery
