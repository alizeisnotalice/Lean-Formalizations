module
public import Gap.Geometry.Proposition83
public import Gap.Endpoint.CommonPruneZero

@[expose] public noncomputable section
namespace YauGap.Paper
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Transport Comparison Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}(X:CommonPhysicalSources hn p pair s ι){c C T K A₀:ℝ}

/-- Deleting actual zero components is an exact operation on the moving
scale, law, and all six physical conclusions of Proposition 8.3. -/
theorem common_moving_trace_bounds_pruneZero (hs:0≤s):
    CommonMovingTraceBounds X.pruneZero c C T K A₀ ↔ CommonMovingTraceBounds X c C T K A₀:=by
  have hScale:=X.pruneZero_scale hs
  have hLaw:=X.pruneZero_law hs
  have hGrad: commonNormalizedScaleStressEnergy X.pruneZero=commonNormalizedScaleStressEnergy X:=by
    unfold commonNormalizedScaleStressEnergy
    rw [hScale]
  constructor
  all_goals
    intro H
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa only [hScale] using H.logRates
    · simpa only [hScale] using H.occupation
    · simpa only [hScale,hLaw,hGrad] using H.gradient
    · simpa only [hScale,hLaw] using H.heat
    · simpa only [hScale] using H.volumeBound
    · simpa only [hScale,hLaw] using H.trace

/-- The two time/spatial integral bounds of 8.3 are preserved under
arbitrary finite nonnegative outer list weights, without a factor equal
to the cardinality. The pointwise estimates remain true row by row. -/
theorem common_moving_trace_bounds_outer_list {κ:Type*}(I:Finset κ)
    (Y:κ→CommonPhysicalSources hn p pair s ι)(m B:κ→ℝ)
    (hm:∀i∈I,0≤m i)(hB:∀i∈I,0≤B i)(hA:0≤A₀)
    (H:∀i∈I,CommonMovingTraceBounds (Y i) c C T (B i) A₀):
    let grad i:=∫⁻t,∫⁻x in centralBand c C s (Y i).scale t,
      ENNReal.ofReal (commonNormalizedScaleStressEnergy (Y i) t x)∂(Y i).law∂logTime T
    let vol i:=∫⁻t,ENNReal.ofReal (s/t)*(round n) (centralBand c C s (Y i).scale t)∂logTime T
    (∑i∈I,ENNReal.ofReal (m i)*grad i)≤ENNReal.ofReal (A₀*(∑i∈I,m i*B i)) ∧
      (∑i∈I,ENNReal.ofReal (m i)*vol i)≤ENNReal.ofReal (A₀*(∑i∈I,m i*B i)):=by
  intro grad vol
  have hS:(∑i∈I,ENNReal.ofReal (m i)*ENNReal.ofReal (A₀*B i))=
      ENNReal.ofReal (A₀*(∑i∈I,m i*B i)):=by
    calc
      _=∑i∈I,ENNReal.ofReal (A₀*(m i*B i)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←ENNReal.ofReal_mul (hm i hi)]
        congr 1
        ring
      _=ENNReal.ofReal (∑i∈I,A₀*(m i*B i)):=by
        symm
        exact ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg hA (mul_nonneg (hm i hi) (hB i hi)))
      _=_:=by rw [Finset.mul_sum]
  exact ⟨(Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (H i hi).gradient).trans_eq hS,
    (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (H i hi).volumeBound).trans_eq hS⟩
end YauGap.Paper
