module
public import Gap.Core.Mixed.Graph

/-! # Variable dimensions and a single common sequence of charges -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

theorem err_tendsto {I : ℕ → Input} {C : ℝ} (r : CommonTestResponses I C) :
    Tendsto (fun i => err (I i).ρ (I i).A (r.a i) (r.b i)) atTop (𝓝 0) := by
  obtain ⟨_,ha,hb,_⟩ := selected_response_defects_tendsto I r
  have he : Tendsto (fun i => energy (weighted (I i).ρ) (I i).A (r.a i-r.b i))
      atTop (𝓝 0) :=
    squeeze_zero (fun i => (I i).pair.2.2.1.energy_nonneg _)
      (fun _ => le_add_of_nonneg_left (massSq_nonneg _ _)) r.difference
  simpa only [err,D,zero_add] using (ha.add hb).add he

theorem common_limit {I : ℕ → Input} {C : ℝ} (r : CommonTestResponses I C)
    (q : ∀ i, Form (I i).dim) (d : ∀ i, Two (I i).dim)
    (hd : ∀ i, Exterior (q i) (d i)) {K : ℝ}
    (hK : ∀ i, bound (I i).ρ (I i).A (r.s i) (q i) (d i) ≤ K) :
    Tendsto (fun i => mixedStressPair (weighted (I i).ρ) (I i).A (r.a i) (q i) -
      (r.s i/2) * mixedRoundPair (r.a i) (q i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    (show Tendsto (fun i => 10 * Real.sqrt (err (I i).ρ (I i).A (r.a i) (r.b i)) * K)
      atTop (𝓝 0) from by
        simpa using (((err_tendsto r).sqrt.const_mul 10).mul_const K))
  have hi := (I i).pair
  have hab : Charge (I i).ρ (r.s i) (r.a i) (r.b i) :=
    (charge_iff hi).mpr fun x hx => (r.chain i x hx).2.1
  rw [Real.norm_eq_abs]
  exact (quantitative_graph (I i).dim_ge hi (r.scale_pos i) (r.smooth i).2.1
    (r.smooth i).2.2.1 hab (hd i)).trans (mul_le_mul_of_nonneg_left (hK i) (by positivity))

def toInput {N : ℕ → ℕ} (e : EndpointSequence N) (i : ℕ) : Input :=
  ⟨N i,e.dimension i,e.ρ i,e.A i,e.smoothPair i,e.u i,e.smooth i,
    (e.normalized i).1,(e.normalized i).2⟩

def toCommon {N : ℕ → ℕ} {e : EndpointSequence N} {C : ℝ} (r : EndpointResponses e C) :
    CommonTestResponses (toInput e) C :=
  ⟨r.s,r.y,r.a,r.b,r.c₂,r.scale_pos,r.smooth,r.centered,r.chain,r.unit_mass,
    r.difference,r.defects,r.mass_bound⟩

end YauGap.Mixed
