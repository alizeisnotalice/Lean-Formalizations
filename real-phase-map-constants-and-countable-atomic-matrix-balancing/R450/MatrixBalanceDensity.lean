module

public import R450.WeightStationarity

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

/-- Exact true optimal positive-definite balancing and the two-density maximum,
for arbitrary injective internal factors, not just rank-one atoms. -/
theorem actual_balance_density [Nonempty n] [Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec)(hV:∀i,Function.Injective (V i).mulVec)
    (hn:∃i,0<k i):
    (∃ Z:WeightPair 𝕜 k,admissible Z ∧ costA U Z.1=balanceCost U V ∧ costA V Z.2=balanceCost U V) ∧
    ∃ ρ:Matrix n n 𝕜, ∃ σ:Matrix m m 𝕜,Density ρ∧Density σ∧
      densityMass (fun i=>V i*(U i)ᴴ) ρ σ=balanceCost U V ∧
      ∀ρ' σ',Density ρ'→Density σ'→densityMass (fun i=>V i*(U i)ᴴ) ρ' σ'≤balanceCost U V := by
  obtain ⟨Z,hZ,hA,hB,hmin⟩:=balance_attained U V hU hV hn
  obtain ⟨ρσ,hρσ,hactive,hact⟩:=active_states_at_minimum U V hZ hmin
  have hAtom:∀i,atomValue (U i) (V i) ρσ.1 ρσ.2 (Z.1 i) (Z.2 i)
      =2*traceNorm (msqrt ρσ.2*(V i*(U i)ᴴ)*msqrt ρσ.1) := by
    intro i
    have hEq:=active_atom_trace_eq (U i) (V i) hρσ.1.1 hρσ.2.1
      (admissible_posDef hZ i).1 (hact i)
    have hBA:Z.2 i*Z.1 i=1:=mul_eq_one_comm.mp (hZ i).2.2
    have he:rtrace (Z.2 i*compression (V i) ρσ.2)=rtrace (Z.1 i*compression (U i) ρσ.1) := by
      rw [hact i,←Matrix.mul_assoc,←Matrix.mul_assoc,hBA,Matrix.one_mul,rtrace_mul_comm]
    unfold atomValue
    rw [hEq,he]
    ring
  have hMass: densityMass (fun i=>V i*(U i)ᴴ) ρσ.1 ρσ.2=balanceCost U V := by
    rw [stateValue_sum_atoms] at hactive
    simp_rw [hAtom,←Finset.mul_sum] at hactive
    change 2*densityMass _ ρσ.1 ρσ.2=costA U Z.1+costA V Z.2 at hactive
    linarith
  refine ⟨⟨Z,hZ,hA,hB⟩,ρσ.1,ρσ.2,hρσ.1,hρσ.2,hMass,?_⟩
  intro ρ' σ' hρ' hσ'
  have hh:=densityMass_le_cost U V hρ' hσ' hZ
  change _≤costA U Z.1+costA V Z.2 at hh
  linarith

end
end R450
