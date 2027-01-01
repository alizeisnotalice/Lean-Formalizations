module

public import Gap.Recovery.Section10.ActualRetainedMarkerHeat
public import Gap.Recovery.Section10.ActualPhasePsiContextHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Physical retained rows have the original unweighted absolute
Laplacian and squared-gradient heat bound, with the original
coefficient and a constant chosen before all dimensions and rows. -/
theorem selected_retained_phase_psi_heat
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ C≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (Iwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      ∃ w:PhysicalCutoff (I k).dim,
        (w.value =ᵐ[round (I k).dim] P.sec10Psi i t)∧
        (∀ᵐ y∂round (I k).dim,w.value y≠0→
          y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t∧
            c j*(1/4:ℝ)^4≤(P.Q i).weight y)∧
        ∀x,‖x‖=Real.sqrt (I k).dim→
          positiveHeatPrimitive (I k).dim t w.derivativeSource x≤ENNReal.ofReal C:=by
  obtain ⟨C,hC,hHeat⟩:=exists_retained_recovery_psi_positive_heat L j hj c hc hK
  refine ⟨C,hC,?_⟩
  intro I B r p Nmin J k T α hJ P Iwide i hi t ht
  let b : SmoothSphereTests (I k).dim := ⟨r.b k,(r.smooth k).2.2.1⟩
  let d : SmoothSphereTests (I k).dim := ⟨r.c₂ k,(r.smooth k).2.2.2⟩
  have hab := roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
      (r.smooth k).2.1 (r.smooth k).2.2.1 (fun x hx=>(r.chain k x hx).2.1)
  have hbd := roundGraph_X_next_of_smooth (p k) (I k).pair (r.s k)
      (r.smooth k).2.2.1 (r.smooth k).2.2.2 (fun x hx=>(r.chain k x hx).2.2)
  have hQ := P.hQ i hi
  have hR : Transport.Range (P.O.physicalSources J i c hc (P.hq i hi)).pruneZero (1/256) 64 T:=by
    rw [←hQ];exact Iwide i hi
  obtain ⟨w,hw,hSupp,hCost⟩:=hHeat (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair
    (r.scale_pos k) (r.smooth k).2.1 b d hab hbd P.O hJ (P.hN i hi) (P.hq i hi)
    (P.hPos i hi) hR ht
  have hEq:w.value=ᵐ[round (I k).dim] P.sec10Psi i t:=by
    unfold RecoveryRetainedSelection.sec10Psi RecoveryRetainedSelection.ctx
    rw [hQ]
    exact hw
  refine ⟨w,hEq,?_,hCost⟩
  filter_upwards [hEq] with y hy hwy
  exact P.sec10Psi_support (Finset.mem_Icc.mpr ⟨hj,hJ⟩) hK i hi t y (hy ▸ hwy)

end YauGap.Recovery
