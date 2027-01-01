module

public import Gap.Endpoint.TimeFubiniPairing
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {Ω T V U : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The true pointwise integral belongs to any closed linear graph
to which the individual physical slices belong. The proof tests against
the Hilbert orthogonal complement on finite time restrictions. -/
theorem finite_time_closed_pair (μ : Measure Ω) (ν : Measure T) [SFinite μ]
    [IsFiniteMeasure ν] (G : Submodule ℝ (Lp V 2 μ × Lp U 2 μ))
    (hG : IsClosed (G : Set (Lp V 2 μ × Lp U 2 μ)))
    {F : Ω × T → V} {D : Ω × T → U} (hF : MemLp F 2 (μ.prod ν)) (hD : MemLp D 2 (μ.prod ν))
    (q : T → Lp V 2 μ) (d : T → Lp U 2 μ)
    (hq : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    (hd : ∀ᵐ t ∂ν, ⇑(d t) =ᵐ[μ] fun x => D (x,t))
    (hSlices : ∀ᵐ t ∂ν, (q t,d t) ∈ G)
    (hQ : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ)
    (hB : MemLp (fun x => ∫ t,D (x,t) ∂ν) 2 μ) :
    (hQ.toLp _,hB.toLp _) ∈ G := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V 2 μ) (Lp U 2 μ)
  let K := G.comap e.toLinearMap
  let W := e.symm (hQ.toLp _,hB.toLp _)
  have hK : IsClosed (K : Set (WithLp 2 (Lp V 2 μ × Lp U 2 μ))) := hG.preimage e.continuous
  have hW : W ∈ Kᗮᗮ := by
    apply (Kᗮ.mem_orthogonal W).mpr
    intro z hz
    obtain ⟨hI₁,hId₁⟩ := finite_time_inner_fubini μ ν hF (WithLp.ofLp z).1 q hq hQ
    obtain ⟨hI₂,hId₂⟩ := finite_time_inner_fubini μ ν hD (WithLp.ofLp z).2 d hd hB
    change ⟪(WithLp.ofLp z).1,hQ.toLp _⟫_ℝ + ⟪(WithLp.ofLp z).2,hB.toLp _⟫_ℝ = 0
    rw [hId₁,hId₂,← integral_add hI₁ hI₂]
    apply integral_eq_zero_of_ae
    filter_upwards [hSlices] with t ht
    have htK : e.symm (q t,d t) ∈ K := by
      change e (e.symm (q t,d t)) ∈ G
      rwa [e.apply_symm_apply]
    exact Submodule.inner_left_of_mem_orthogonal htK hz
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hW
  change W ∈ closure (K : Set _) at hW
  rw [hK.closure_eq] at hW
  change e W ∈ G at hW
  simpa only [W,e.apply_symm_apply] using hW

end YauGap.Endpoint
