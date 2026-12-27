module

public import R450.DensityStates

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

/-- Internal weights on each of the actual finite dimensional factor spaces. -/
abbrev Internal (𝕜:Type*) {ι:Type*} (k:ι→ℕ) :=
  ∀ i,Matrix (Fin (k i)) (Fin (k i)) 𝕜

abbrev WeightPair (𝕜:Type*) {ι:Type*} (k:ι→ℕ) := Internal 𝕜 k × Internal 𝕜 k

/-- Pair representation of positive definite weights and their genuine inverses. -/
def admissible (Z:WeightPair 𝕜 k):Prop :=
  ∀i,(Z.1 i).PosSemidef ∧ (Z.2 i).PosSemidef ∧ Z.1 i*Z.2 i=1

def leftSum (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k):Matrix n n 𝕜 :=
  ∑ i,U i*A i*(U i)ᴴ

def costA (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k):ℝ := ‖leftSum U A‖

def costSum (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k):ℝ := costA U Z.1+costA V Z.2

def costGeom (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k):ℝ := Real.sqrt (costA U Z.1*costA V Z.2)

/-- The actual balancing infimum. Every pair arises from positive definite A,
and each positive definite A gives such a pair. -/
def balanceCost (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜):ℝ :=
  sInf (costGeom U V '' {Z:WeightPair 𝕜 k | admissible Z})

lemma admissible_one : admissible (𝕜:=𝕜) (k:=k) ((fun _=>1),(fun _=>1)) := by
  intro i
  exact ⟨Matrix.PosSemidef.one,Matrix.PosSemidef.one,one_mul _⟩

lemma admissible_posDef {Z:WeightPair 𝕜 k} (h:admissible Z) (i:ι) :
    (Z.1 i).PosDef ∧ (Z.2 i).PosDef ∧ Z.2 i=(Z.1 i)⁻¹ := by
  obtain ⟨hA,hB,hi⟩:=h i
  have hu:IsUnit (Z.1 i):=isUnit_iff_exists_inv.mpr ⟨Z.2 i,hi⟩
  have hu':IsUnit (Z.2 i):=isUnit_iff_exists_inv'.mpr ⟨Z.1 i,hi⟩
  exact ⟨hA.posDef_iff_isUnit.mpr hu,hB.posDef_iff_isUnit.mpr hu',
    (Matrix.inv_eq_right_inv hi).symm⟩

lemma admissible_of_posDef {A:Internal 𝕜 k} (hA:∀i,(A i).PosDef) :
    admissible (A,fun i=>(A i)⁻¹) := by
  intro i
  exact ⟨(hA i).posSemidef,(Matrix.posDef_inv_iff.mpr (hA i)).posSemidef,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA i).isUnit)⟩

lemma leftSum_psd (U:∀i,Matrix n (Fin (k i)) 𝕜) {A:Internal 𝕜 k}
    (hA:∀i,(A i).PosSemidef) : (leftSum U A).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun i _=>(hA i).mul_mul_conjTranspose_same (U i))

lemma leftSum_atom_le (U:∀i,Matrix n (Fin (k i)) 𝕜) {A:Internal 𝕜 k}
    (hA:∀i,(A i).PosSemidef) (i:ι) : U i*A i*(U i)ᴴ≤leftSum U A := by
  apply Matrix.le_iff.mpr
  have hh:=Matrix.posSemidef_sum (Finset.univ.erase i)
    (fun j _=>(hA j).mul_mul_conjTranspose_same (U j))
  rw [leftSum,←Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_cancel_right]
  exact hh

lemma costA_nonneg (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k):0≤costA U A :=
  norm_nonneg _

lemma matrix_left_inverse (U:Matrix m n 𝕜) (h:Function.Injective U.mulVec) :
    ∃ L:Matrix n m 𝕜,L*U=1 := by
  obtain ⟨g,hg⟩:=U.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨LinearMap.toMatrix' g,Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',Matrix.mulVecLin_one,hg]

lemma factor_norm_bound (U:∀i,Matrix n (Fin (k i)) 𝕜)
    (L:∀i,Matrix (Fin (k i)) n 𝕜) (hL:∀i,L i*U i=1)
    {A:Internal 𝕜 k} (hA:∀i,(A i).PosSemidef) (i:ι) :
    ‖A i‖≤‖L i‖^2 * costA U A := by
  have he:A i=L i*(U i*A i*(U i)ᴴ)*(L i)ᴴ := by
    have hh:(U i)ᴴ*(L i)ᴴ=1 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (hL i)
    calc
      A i= (L i*U i)*A i*((U i)ᴴ*(L i)ᴴ) := by rw [hL i,hh,Matrix.one_mul,Matrix.mul_one]
      _=L i*(U i*A i*(U i)ᴴ)*(L i)ᴴ := by simp only [Matrix.mul_assoc]
  have hB:=psd_norm_mono ((hA i).mul_mul_conjTranspose_same (U i))
    (leftSum_psd U hA) (leftSum_atom_le U hA i)
  calc
    ‖A i‖=‖L i*(U i*A i*(U i)ᴴ)*(L i)ᴴ‖ := congrArg norm he
    _≤‖L i*(U i*A i*(U i)ᴴ)‖*‖(L i)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _≤(‖L i‖*‖U i*A i*(U i)ᴴ‖)*‖L i‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _≤‖L i‖^2*costA U A := by
      unfold costA
      rw [show ‖L i‖*‖U i*A i*(U i)ᴴ‖*‖L i‖=‖L i‖^2*‖U i*A i*(U i)ᴴ‖ by ring]
      exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)

lemma admissible_closed : IsClosed {Z:WeightPair 𝕜 k | admissible Z} := by
  rw [show {Z:WeightPair 𝕜 k | admissible Z} =
    ⋂i,{Z:WeightPair 𝕜 k | (Z.1 i).PosSemidef ∧ (Z.2 i).PosSemidef ∧ Z.1 i*Z.2 i=1} by
      ext Z; simp [admissible]]
  apply isClosed_iInter
  intro i
  exact (isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
    ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const))

lemma costA_continuous (U:∀i,Matrix n (Fin (k i)) 𝕜):Continuous (costA U) := by
  unfold costA leftSum
  fun_prop

lemma costSum_continuous (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜):
    Continuous (costSum U V) :=
  ((costA_continuous U).comp continuous_fst).add ((costA_continuous V).comp continuous_snd)

/-- Bounded sublevels are compact even though the cone of PD matrices alone is
open relative to the Hermitian subspace. Including the inverse as a coordinate
keeps all limits inside the actual positive definite weights. -/
theorem weight_sublevel_compact (U:∀i,Matrix n (Fin (k i)) 𝕜)
    (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec) (hV:∀i,Function.Injective (V i).mulVec)
    {M:ℝ} (hM:0≤M):IsCompact {Z:WeightPair 𝕜 k | admissible Z ∧ costSum U V Z≤M} := by
  classical
  choose L hL using fun i=>matrix_left_inverse (U i) (hU i)
  choose W hW using fun i=>matrix_left_inverse (V i) (hV i)
  let K:ℝ:=M*(∑i,(‖L i‖^2+‖W i‖^2))
  have hK:0≤K:=mul_nonneg hM (Finset.sum_nonneg fun i _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact admissible_closed.inter (isClosed_le (costSum_continuous U V) continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    intro Z hZ
    have hZ' : admissible Z ∧ costSum U V Z≤M := hZ
    have ha:costA U Z.1≤M:=by
      have hb:=costA_nonneg V Z.2
      exact (le_add_of_nonneg_right hb).trans hZ'.2
    have hb:costA V Z.2≤M:=by
      have ha:=costA_nonneg U Z.1
      exact (le_add_of_nonneg_left ha).trans hZ'.2
    rw [Prod.norm_def,max_le_iff]
    constructor
    · apply (pi_norm_le_iff_of_nonneg hK).mpr
      intro i
      have hi := factor_norm_bound U L hL (fun j=>(hZ'.1 j).1) i
      have hI : ‖L i‖^2≤∑i,(‖L i‖^2+‖W i‖^2) := by
        exact (le_add_of_nonneg_right (sq_nonneg ‖W i‖)).trans
          (Finset.single_le_sum (f:=fun i=>‖L i‖^2+‖W i‖^2)
            (fun j _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      exact hi.trans ((mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
        (by unfold K; rw [mul_comm M];exact mul_le_mul_of_nonneg_right hI hM))
    · apply (pi_norm_le_iff_of_nonneg hK).mpr
      intro i
      have hi := factor_norm_bound V W hW (fun j=>(hZ'.1 j).2.1) i
      have hI : ‖W i‖^2≤∑i,(‖L i‖^2+‖W i‖^2) := by
        exact (le_add_of_nonneg_left (sq_nonneg ‖L i‖)).trans
          (Finset.single_le_sum (f:=fun i=>‖L i‖^2+‖W i‖^2)
            (fun j _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      exact hi.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
        (by unfold K; rw [mul_comm M];exact mul_le_mul_of_nonneg_right hI hM))

theorem weight_minimum_sum (U:∀i,Matrix n (Fin (k i)) 𝕜)
    (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec) (hV:∀i,Function.Injective (V i).mulVec):
    ∃ Z:WeightPair 𝕜 k,admissible Z ∧ ∀ Y:WeightPair 𝕜 k,admissible Y→costSum U V Z≤costSum U V Y := by
  let Z₀:WeightPair 𝕜 k:=((fun _=>1),fun _=>1)
  let M:=costSum U V Z₀
  have hM:0≤M:=add_nonneg (norm_nonneg _) (norm_nonneg _)
  let S: Set (WeightPair 𝕜 k):={Z|admissible Z ∧ costSum U V Z≤M}
  have hz:Z₀∈S:=⟨admissible_one,le_rfl⟩
  obtain ⟨Z,hZ,hmin⟩:=
    (weight_sublevel_compact U V hU hV hM).exists_isMinOn ⟨Z₀,hz⟩ (costSum_continuous U V).continuousOn
  refine ⟨Z,hZ.1,fun Y hY=>?_⟩
  by_cases h:costSum U V Y≤M
  · exact hmin ⟨hY,h⟩
  · exact hZ.2.trans (le_of_lt (lt_of_not_ge h))

end
end R450
