module

public import R450.AmpPairing
public import R450.MatrixBalanceDensity

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m l:Type*}[Fintype n][Fintype m][Fintype l]
variable [DecidableEq n][DecidableEq m][DecidableEq l]
variable {ι:Type*}[Fintype ι]

lemma amp_pair_sum (W:ι→Matrix l l 𝕜)(T:ι→Matrix m n 𝕜)
    (X:Matrix n l 𝕜)(Y:Matrix m l 𝕜):
    inner 𝕜 (flattenMatrix Y) (matCLM (∑i,W i⊗ₖT i) (flattenMatrix X)) =
      ∑i,Matrix.trace (((W i).map star)ᴴ*(Yᴴ*T i*X)):=by
  have he:matCLM (∑i,W i⊗ₖT i)=(∑i,matCLM (W i⊗ₖT i)):=by simp [matCLM]
  rw [he]
  have hApp:(∑i,matCLM (W i⊗ₖT i)) (flattenMatrix X)=
      ∑i,matCLM (W i⊗ₖT i) (flattenMatrix X):=by simp
  rw [hApp,inner_sum]
  simp_rw [kronecker_pairing]

lemma cbNorm_le_density_bound (T:ι→Matrix m n 𝕜){C:ℝ}(hC:0≤C)
    (h:∀ρ σ,Density ρ→Density σ→densityMass T ρ σ≤C):
    cbNorm T≤ENNReal.ofReal C:=by
  apply iSup_le
  intro level
  apply iSup_le
  intro W
  apply ENNReal.ofReal_le_ofReal
  apply opNorm_le_unit_re_pair (matCLM (∑ i,W.1 i⊗ₖT i)) hC
  intro x y hx hy
  let X:=unflattenMatrix x
  let Y:=unflattenMatrix y
  have hX:flattenMatrix X=x:=flatten_unflatten x
  have hY:flattenMatrix Y=y:=flatten_unflatten y
  rw [←hX,←hY,amp_pair_sum]
  calc
    _≤‖∑i,Matrix.trace (((W.1 i).map star)ᴴ*(Yᴴ*T i*X))‖:=RCLike.re_le_norm _
    _≤∑i,‖Matrix.trace (((W.1 i).map star)ᴴ*(Yᴴ*T i*X))‖:=norm_sum_le _ _
    _≤∑i,traceNorm (Yᴴ*T i*X):=by
      apply Finset.sum_le_sum
      intro i hi
      exact traceNorm_dual_abs_bound _ _ (by rw [norm_matrix_star];exact W.2 i)
    _=densityMass T (X*Xᴴ) (Y*Yᴴ):=by
      unfold densityMass
      apply Finset.sum_congr rfl
      intro i hi
      exact traceNorm_density_pair (T i) X Y
    _≤C:=h _ _ (unit_flatten_density X (by rw [hX,hx])) (unit_flatten_density Y (by rw [hY,hy]))

def embeddingRows (e:n↪l):Matrix n l 𝕜 := fun i a=>if e i=a then 1 else 0

lemma embeddingRows_gram (e:n↪l):
    (embeddingRows (𝕜:=𝕜) e)*(embeddingRows (𝕜:=𝕜) e)ᴴ=1:=by
  ext i j
  simp only [Matrix.mul_apply,embeddingRows,Matrix.conjTranspose_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff,eq_comm]
  · intro b hb hne
    simp [Ne.symm hne]
  · simp

lemma density_flatten_padding (ρ:Matrix n n 𝕜)(hρ:Density ρ)(e:n↪l):
    ∃X:Matrix n l 𝕜,X*Xᴴ=ρ ∧ ‖flattenMatrix X‖=1:=by
  let S:=msqrt ρ
  let E:Matrix n l 𝕜:=embeddingRows e
  have hS:Sᴴ=S:=msqrt_hermitian _
  have hs:S*S=ρ:=msqrt_sq hρ.1
  have he:(S*E)*(S*E)ᴴ=ρ:=by
    rw [Matrix.conjTranspose_mul,hS]
    calc
      S*E*(Eᴴ*S)=S*(E*Eᴴ)*S:=by simp only [Matrix.mul_assoc]
      _=ρ:=by rw [show E*Eᴴ=1 from embeddingRows_gram e,Matrix.mul_one,hs]
  refine ⟨S*E,he,?_⟩
  have hq:=flattenMatrix_norm_sq (S*E)
  unfold frobSq at hq
  rw [rtrace_mul_comm,he,rtrace,hρ.2,RCLike.one_re] at hq
  nlinarith [norm_nonneg (flattenMatrix (S*E))]

/-- Every pair of genuine density matrices is achieved as a test of one finite
amplification. No rank/invertibility assumption is imposed on the densities. -/
lemma densityMass_le_cbNorm (T:ι→Matrix m n 𝕜)[Nonempty n][Nonempty m]
    (ρ:Matrix n n 𝕜)(σ:Matrix m m 𝕜)(hρ:Density ρ)(hσ:Density σ):
    ENNReal.ofReal (densityMass T ρ σ)≤cbNorm T:=by
  classical
  let L:=Fintype.card n+Fintype.card m
  have hL:0<L:=by have:=Fintype.card_pos (α:=n);omega
  let en:n↪Fin L:=(Fintype.equivFin n).toEmbedding.trans ⟨Fin.castLE (by dsimp [L];omega),Fin.castLE_injective _⟩
  let em:m↪Fin L:=(Fintype.equivFin m).toEmbedding.trans ⟨Fin.castLE (by dsimp [L];omega),Fin.castLE_injective _⟩
  obtain ⟨X,hX,hx⟩:=density_flatten_padding ρ hρ en
  obtain ⟨Y,hY,hy⟩:=density_flatten_padding σ hσ em
  choose W hW hEq using (fun i:ι=>traceNorm_dual_attained (Yᴴ*T i*X))
  let V:ι→Matrix (Fin L) (Fin L) 𝕜:=fun i=>(W i).map star
  have hV:∀i,‖V i‖≤1:=fun i=>by change ‖(W i).map star‖≤1;rw [norm_matrix_star];exact hW i
  have hm: RCLike.re (inner 𝕜 (flattenMatrix Y) (matCLM (∑i,V i⊗ₖT i) (flattenMatrix X))) =
      densityMass T ρ σ := by
    rw [amp_pair_sum]
    simp only [map_sum]
    unfold densityMass
    apply Finset.sum_congr rfl
    intro i hi
    change rtrace (((V i).map star)ᴴ*(Yᴴ*T i*X))=_
    have hStar:(V i).map star=W i:=by ext a b;simp [V]
    rw [hStar,hEq]
    change traceNorm (Yᴴ*T i*X)=_
    rw [traceNorm_density_pair,hX,hY]
  have hNorm:=norm_inner_le_norm (𝕜:=𝕜) (flattenMatrix Y) (matCLM (∑i,V i⊗ₖT i) (flattenMatrix X))
  have hbd: densityMass T ρ σ≤‖∑i,V i⊗ₖT i‖:=by
    rw [←hm]
    apply (RCLike.re_le_norm _).trans
    rw [hy,one_mul] at hNorm
    apply hNorm.trans
    change _≤‖matCLM (∑i,V i⊗ₖT i)‖
    simpa only [hx,mul_one] using (matCLM (∑i,V i⊗ₖT i)).le_opNorm (flattenMatrix X)
  exact (ENNReal.ofReal_le_ofReal hbd).trans
    ((le_iSup (fun W:{W:ι→Matrix (Fin L) (Fin L) 𝕜//∀i,‖W i‖≤1}=>ENNReal.ofReal ‖∑i,W.1 i⊗ₖT i‖) ⟨V,hV⟩).trans
      (le_iSup (fun l:{l:ℕ//0<l}=>⨆W:{W:ι→Matrix (Fin l.1) (Fin l.1) 𝕜//∀i,‖W i‖≤1},ENNReal.ofReal ‖∑i,W.1 i⊗ₖT i‖) ⟨L,hL⟩))

theorem actual_finite_balancing [Nonempty n][Nonempty m][DecidableEq ι]
    {k:ι→ℕ}(U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec)(hV:∀i,Function.Injective (V i).mulVec)(hn:∃i,0<k i):
    cbNorm (fun i=>V i*(U i)ᴴ)=ENNReal.ofReal (balanceCost U V) ∧
    (∃Z:WeightPair 𝕜 k,admissible Z ∧ costA U Z.1=balanceCost U V ∧ costA V Z.2=balanceCost U V) ∧
    ∃ρ σ,Density ρ∧Density σ∧densityMass (fun i=>V i*(U i)ᴴ) ρ σ=balanceCost U V ∧
      ∀ρ' σ',Density ρ'→Density σ'→densityMass (fun i=>V i*(U i)ᴴ) ρ' σ'≤balanceCost U V:=by
  obtain ⟨hW,ρ,σ,hρ,hσ,hEq,hBound⟩:=actual_balance_density U V hU hV hn
  refine ⟨le_antisymm (cbNorm_le_density_bound _ ?_ hBound) ?_,hW,ρ,σ,hρ,hσ,hEq,hBound⟩
  · rw [←hEq]
    exact Finset.sum_nonneg fun i _=>traceNorm_nonneg _
  · rw [←hEq]
    exact densityMass_le_cbNorm _ ρ σ hρ hσ

end
end R450
