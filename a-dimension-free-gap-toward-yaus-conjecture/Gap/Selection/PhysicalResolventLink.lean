module

public import Gap.Selection.WeightedPoissonInverse
public import Gap.Selection.CompactResolvent

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weightedH2X_scale (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (s : ℝ) :
    weightedH2X p hρ s = s • weightedH2X p hρ 1 := by
  apply ContinuousLinearMap.ext
  intro u
  have hSmul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (c : ℝ) (F : RoundDomain n →L[ℝ] H) : (c • F) u = c • F u := rfl
  simp only [hSmul, weightedH2X, ContinuousLinearMap.comp_apply, one_smul, map_smul]

/-- Match the entire family of actual round-graph response resolvents with
the scalar functional calculus of the positive compact inverse. -/
theorem physical_resolvent_eq_poisson_resolvent (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] {s : ℝ} (hs : 0 < s)
    (f : centeredWeighted ρ) :
    centeredWeightedResolvent hn hPair p hs f = (actualWeightedPoisson hn hPair p).P s f := by
  let T := actualWeightedPoisson hn hPair p
  let G := weightedGraphShift hn p hPair.1.continuous hs
  let u := G.symm f.val
  let v := centeredWeightedResolvent hn hPair p hs f
  let q : centeredWeighted ρ :=
    ⟨weightedH2X p hPair.1.continuous 1 u,weighted_graph_X_centered hn hPair p 1 u⟩
  have hv : v.val = weightedH2Value p u := rfl
  have hTq : T.op q = v := centeredWeightedPoisson_graph hn hPair p u (hv ▸ v.property)
  have hGraph : weightedH2Value p u + weightedH2X p hPair.1.continuous s u = f.val :=
    (weightedGraphShift_apply hn p hPair.1.continuous hs u).symm.trans (G.apply_symm_apply f.val)
  have hSolve : f = T.op q + s • q := by
    apply Subtype.ext
    change f.val = (T.op q).val + s • q.val
    rw [hTq,hv,← hGraph,weightedH2X_scale]
    rfl
  have hq : T.flux s f = q := (T.flux_iff hs f q).2 hSolve
  change v = T.op (T.flux s f)
  rw [hq,hTq]

end YauGap.Selection
