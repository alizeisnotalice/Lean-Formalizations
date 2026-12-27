module

public import R450.WeightBalance
public import Mathlib.Topology.Sion

@[expose] public section
namespace R450
open Matrix Set Filter Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

/-- The actual Schur relaxation of A>0 and B=A⁻¹; positivity forces A>0
and B≥A⁻¹ even when no a priori invertibility is imposed. -/
def relaxed (Z:WeightPair 𝕜 k):Prop :=
  ∀i,(Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)).PosSemidef

theorem schur_block_posDef {A B:Matrix n n 𝕜}
    (h:(Matrix.fromBlocks A 1 1 B).PosSemidef) : A.PosDef := by
  have hA:A.PosSemidef:=by
    have hh:=h.submatrix (Sum.inl:n→n⊕n)
    have he:(Matrix.fromBlocks A 1 1 B).submatrix (Sum.inl:n→n⊕n) Sum.inl=A:=by ext i j;rfl
    rwa [he] at hh
  apply hA.posDef_iff_mulVec_injective.mpr
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective A.mulVecLin)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hxA:A *ᵥ x=0:=hx
  let y:n⊕n→𝕜:=Sum.elim x (0:n→𝕜)
  have hy:(Matrix.fromBlocks A 1 1 B)*ᵥy=Sum.elim (0:n→𝕜) x:=by
    simp [Matrix.fromBlocks_mulVec,y,Function.comp_def,hxA]
    funext j
    cases j <;> simp [Matrix.mulVec,dotProduct]
  have hy0:star y ⬝ᵥ ((Matrix.fromBlocks A 1 1 B)*ᵥy)=0:=by
    rw [hy,dotProduct,Fintype.sum_sum_type]
    simp [y,Pi.star_apply]
  have hh:=h.dotProduct_mulVec_zero_iff.mp hy0
  rw [hy] at hh
  exact funext fun j=>congrFun hh (Sum.inr j)

theorem schur_block_iff {A B:Matrix n n 𝕜} (hA:A.PosDef) :
    (Matrix.fromBlocks A 1 1 B).PosSemidef ↔ A⁻¹≤B := by
  letI : Invertible A:=hA.isUnit.invertible
  simpa [Matrix.le_iff] using Matrix.PosDef.fromBlocks₁₁ (1:Matrix n n 𝕜) B hA

lemma relaxed_of_admissible {Z:WeightPair 𝕜 k} (h:admissible Z):relaxed Z := by
  intro i
  obtain ⟨ha,_,hb⟩:=admissible_posDef h i
  exact (schur_block_iff ha).mpr (le_of_eq hb.symm)

lemma relaxed_closed:IsClosed {Z:WeightPair 𝕜 k|relaxed Z} := by
  rw [show {Z:WeightPair 𝕜 k|relaxed Z} =
    ⋂i,{Z:WeightPair 𝕜 k|(Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)).PosSemidef} by
      ext Z;simp [relaxed]]
  exact isClosed_iInter fun i=>isClosed_setOfPred_posSemidef.preimage (by fun_prop)

lemma relaxed_convex:Convex ℝ {Z:WeightPair 𝕜 k|relaxed Z} := by
  intro Z hZ W hW a b ha hb hab i
  have hz:relaxed Z:=hZ
  have hw:relaxed W:=hW
  -- Use block extensionality to expose the two diagonal blocks.
  have hEq:a • Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)+
      b • Matrix.fromBlocks (W.1 i) 1 1 (W.2 i)=
      Matrix.fromBlocks (a • Z.1 i+b • W.1 i) (1:Matrix (Fin (k i)) (Fin (k i)) 𝕜) 1
        (a • Z.2 i+b • W.2 i) := by
    rw [Matrix.fromBlocks_smul,Matrix.fromBlocks_smul,Matrix.fromBlocks_add,←add_smul,hab,one_smul]
  have hh':(a • Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)+
      b • Matrix.fromBlocks (W.1 i) 1 1 (W.2 i)).PosSemidef :=
    ((hz i).smul ha).add ((hw i).smul hb)
  rw [hEq] at hh'
  exact hh'

lemma leftSum_mono (U:∀i,Matrix n (Fin (k i)) 𝕜) {A B:Internal 𝕜 k}
    (h:∀i,A i≤B i):leftSum U A≤leftSum U B := by
  apply Matrix.le_iff.mpr
  unfold leftSum
  rw [←Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  rw [←Matrix.sub_mul,←Matrix.mul_sub]
  exact (Matrix.le_iff.mp (h i)).mul_mul_conjTranspose_same _

lemma inverse_cost_le_relaxed (U:∀i,Matrix n (Fin (k i)) 𝕜)
    (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k}(hZ:relaxed Z) :
    admissible (Z.1,fun i=>(Z.1 i)⁻¹) ∧
      costSum U V (Z.1,fun i=>(Z.1 i)⁻¹)≤costSum U V Z := by
  have hA:∀i,(Z.1 i).PosDef:=fun i=>schur_block_posDef (hZ i)
  have hB:∀i,(Z.2 i).PosSemidef:=fun i=>by
    have hh:=(hZ i).submatrix (Sum.inr:Fin (k i)→Fin (k i)⊕Fin (k i))
    have he:(Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)).submatrix
        (Sum.inr:Fin (k i)→Fin (k i)⊕Fin (k i)) Sum.inr=Z.2 i:=by ext j l;rfl
    rwa [he] at hh
  have hle:∀i,(Z.1 i)⁻¹≤Z.2 i:=fun i=>(schur_block_iff (hA i)).mp (hZ i)
  refine ⟨admissible_of_posDef hA,?_⟩
  unfold costSum costA
  apply add_le_add le_rfl
  exact psd_norm_mono (leftSum_psd _ (fun i=>(Matrix.posDef_inv_iff.mpr (hA i)).posSemidef))
    (leftSum_psd _ hB) (leftSum_mono V hle)

end
end R450
