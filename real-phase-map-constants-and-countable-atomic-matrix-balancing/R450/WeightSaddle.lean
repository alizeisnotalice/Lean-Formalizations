module

public import R450.WeightSaddleBase

@[expose] public section
namespace R450
open Matrix Set Filter Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

/-- A compact convex Schur relaxation containing the actual global minimizer
in the interior of its norm constraint. Sion's genuine saddle point theorem
then selects states active at that very minimizer, not a presumed maximizer. -/
theorem state_saddle_at_minimum [Nonempty n] [Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k}(hZ:admissible Z)
    (hmin:∀Y,admissible Y→costSum U V Z≤costSum U V Y):
    ∃ ρσ:StatePair 𝕜 n m,ρσ∈stateSet ∧ stateValue U V Z ρσ=costSum U V Z ∧
      ∀ Y:WeightPair 𝕜 k,relaxed Y→‖Y‖≤‖Z‖+1→ stateValue U V Z ρσ≤stateValue U V Y ρσ := by
  classical
  have hz:Z∈weightBox Z:=weightBox_mem_self hZ
  obtain ⟨a,ha,b,hb,hs⟩:=weightBox_saddle U V hZ
  obtain ⟨s,hsY,hsa⟩:=stateValue_attained_costSum U V ha.1
  have hminRelax:costSum U V Z≤costSum U V a :=
    (hmin _ (inverse_cost_le_relaxed U V ha.1).1).trans (inverse_cost_le_relaxed U V ha.1).2
  have h1:costSum U V a≤stateValue U V a b:=hsa.symm.trans_le (hs a ha s hsY)
  have h2:stateValue U V a b≤stateValue U V Z b:=hs Z hz b hb
  have h3:stateValue U V Z b≤costSum U V Z:=stateValue_le_costSum U V hz.1 hb
  have heq:stateValue U V Z b=costSum U V Z :=
    le_antisymm h3 (hminRelax.trans (h1.trans h2))
  refine ⟨b,hb,heq,fun W hW hn=>?_⟩
  have hWx:W∈weightBox Z:=⟨hW,by rwa [mem_closedBall,dist_zero_right]⟩
  rw [heq]
  exact hminRelax.trans (h1.trans (hs W hWx b hb))

end
end R450
