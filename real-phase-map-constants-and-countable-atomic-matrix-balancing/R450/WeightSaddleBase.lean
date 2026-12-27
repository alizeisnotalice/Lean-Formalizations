module

public import R450.MatrixRelaxation
public import R450.AffineSaddle

@[expose] public section
namespace R450
open Matrix Set Filter Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

abbrev StatePair (𝕜:Type*) (n m:Type*) := Matrix n n 𝕜 × Matrix m m 𝕜

def stateSet : Set (StatePair 𝕜 n m) :=
  {ρ:Matrix n n 𝕜|Density ρ} ×ˢ {σ:Matrix m m 𝕜|Density σ}

/-- The true two-density variational expression on both actual weight matrices. -/
def stateValue (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k) (ρσ:StatePair 𝕜 n m):ℝ :=
  rtrace (leftSum U Z.1 * ρσ.1)+rtrace (leftSum V Z.2 * ρσ.2)

lemma leftSum_add (U:∀i,Matrix n (Fin (k i)) 𝕜) (A B:Internal 𝕜 k):
    leftSum U (A+B)=leftSum U A+leftSum U B := by
  unfold leftSum
  simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

lemma stateValue_affine_weight (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z W:WeightPair 𝕜 k) (ρσ:StatePair 𝕜 n m) (a b:ℝ) :
    stateValue U V (a • Z+b • W) ρσ = a*stateValue U V Z ρσ+b*stateValue U V W ρσ := by
  unfold stateValue
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leftSum_add,Pi.smul_def,leftSum_smul,
    Matrix.add_mul,Matrix.smul_mul,rtrace_add,rtrace_smul]
  ring

lemma stateValue_affine_state (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k) (ρσ τω:StatePair 𝕜 n m) (a b:ℝ) :
    stateValue U V Z (a • ρσ+b • τω)=a*stateValue U V Z ρσ+b*stateValue U V Z τω := by
  unfold stateValue
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Matrix.mul_add,Matrix.mul_smul,rtrace_add,rtrace_smul]
  ring

lemma stateValue_continuous_weight (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (ρσ:StatePair 𝕜 n m):Continuous (fun Z=>stateValue U V Z ρσ) := by
  unfold stateValue leftSum rtrace
  fun_prop

lemma stateValue_continuous_state (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k):Continuous (stateValue U V Z) := by
  unfold stateValue rtrace
  fun_prop

lemma relaxed_sums_psd (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k} (hZ:relaxed Z):
    (leftSum U Z.1).PosSemidef ∧ (leftSum V Z.2).PosSemidef := by
  refine ⟨leftSum_psd U (fun i=>(schur_block_posDef (hZ i)).posSemidef),leftSum_psd V ?_⟩
  intro i
  have hh:=(hZ i).submatrix (Sum.inr:Fin (k i)→Fin (k i)⊕Fin (k i))
  have he:(Matrix.fromBlocks (Z.1 i) 1 1 (Z.2 i)).submatrix
      (Sum.inr:Fin (k i)→Fin (k i)⊕Fin (k i)) Sum.inr=Z.2 i := by ext j l;rfl
  rwa [he] at hh

lemma stateValue_le_costSum (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k} (hZ:relaxed Z)
    {ρσ:StatePair 𝕜 n m} (hρσ:ρσ∈stateSet):
    stateValue U V Z ρσ≤costSum U V Z := by
  obtain ⟨hA,hB⟩:=relaxed_sums_psd U V hZ
  exact add_le_add (density_trace_bound hA hρσ.1) (density_trace_bound hB hρσ.2)

lemma stateValue_attained_costSum [Nonempty n] [Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k} (hZ:relaxed Z) :
    ∃ ρσ:StatePair 𝕜 n m,ρσ∈stateSet∧stateValue U V Z ρσ=costSum U V Z := by
  obtain ⟨hA,hB⟩:=relaxed_sums_psd U V hZ
  obtain ⟨ρ,hρ,hρ'⟩:=density_trace_attained hA
  obtain ⟨σ,hσ,hσ'⟩:=density_trace_attained hB
  refine ⟨(ρ,σ),⟨hρ,hσ⟩,?_⟩
  exact congrArg₂ (·+·) hρ' hσ'


def weightBox (Z:WeightPair 𝕜 k):Set (WeightPair 𝕜 k) :=
  {W|relaxed W} ∩ closedBall 0 (‖Z‖+1)

lemma weightBox_mem_self {Z:WeightPair 𝕜 k} (hZ:admissible Z) : Z∈weightBox Z :=
  ⟨relaxed_of_admissible hZ,by rw [mem_closedBall,dist_zero_right];linarith⟩

lemma weightBox_compact (Z:WeightPair 𝕜 k) : IsCompact (weightBox Z) :=
  (isCompact_closedBall _ _).inter_left relaxed_closed

lemma weightBox_convex (Z:WeightPair 𝕜 k) : Convex ℝ (weightBox Z) := by
  apply relaxed_convex.inter
  intro A hA B hB a b ha hb hab
  rw [mem_closedBall,dist_zero_right] at hA hB ⊢
  calc
    ‖a • A+b • B‖≤‖a • A‖+‖b • B‖:=norm_add_le _ _
    _=a*‖A‖+b*‖B‖:=by rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),RCLike.real_smul_eq_coe_smul (K:=𝕜),norm_smul,norm_smul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg ha,abs_of_nonneg hb]
    _≤a*(‖Z‖+1)+b*(‖Z‖+1):=add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
    _=‖Z‖+1:=by rw [←add_mul,hab,one_mul]

lemma stateSet_compact : IsCompact (stateSet (𝕜:=𝕜) (n:=n) (m:=m)) :=
  density_compact.prod density_compact
lemma stateSet_convex : Convex ℝ (stateSet (𝕜:=𝕜) (n:=n) (m:=m)) :=
  density_convex.prod density_convex
lemma stateSet_nonempty [Nonempty n] [Nonempty m] : (stateSet (𝕜:=𝕜) (n:=n) (m:=m)).Nonempty :=
  density_nonempty.prod density_nonempty

/-- Prove the saddle property on the actual PSD-pair feasible box. -/
theorem weightBox_saddle [Nonempty n] [Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k}(hZ:admissible Z) :
    ∃ a∈weightBox Z,∃ b∈stateSet,∀a'∈weightBox Z,∀b'∈stateSet,
      stateValue U V a b'≤stateValue U V a' b := by
  exact actual_affine_saddle (X:=weightBox Z) (Y:=stateSet (𝕜:=𝕜) (n:=n) (m:=m)) ⟨Z,weightBox_mem_self hZ⟩ (weightBox_compact Z) (weightBox_convex Z)
    stateSet_nonempty stateSet_compact stateSet_convex (stateValue U V)
    (stateValue_continuous_weight U V) (stateValue_continuous_state U V)
    (stateValue_affine_weight U V) (stateValue_affine_state U V)

end
end R450
