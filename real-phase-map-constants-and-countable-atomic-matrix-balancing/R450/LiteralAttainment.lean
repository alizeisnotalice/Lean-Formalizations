module

public import R450.LiteralFinite

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace Cardinal
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {n m:Type*}[Fintype n][Fintype m][DecidableEq n][DecidableEq m]
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {k:ι→ℕ}

lemma densityMass_attained_level (T:ι→Matrix m n 𝕜)[Nonempty n][Nonempty m]
    (ρ:Matrix n n 𝕜)(σ:Matrix m m 𝕜)(hρ:Density ρ)(hσ:Density σ):
    ∃W:ι→Matrix (Fin (max (Fintype.card n) (Fintype.card m))) (Fin (max (Fintype.card n) (Fintype.card m))) 𝕜,
      (∀i,‖W i‖≤1) ∧ densityMass T ρ σ≤‖∑i,W i⊗ₖT i‖:=by
  classical
  let L:=max (Fintype.card n) (Fintype.card m)
  have hL:0<L:=lt_of_lt_of_le (Fintype.card_pos (α:=n)) (le_max_left _ _)
  let en:n↪Fin L:=(Fintype.equivFin n).toEmbedding.trans ⟨Fin.castLE (le_max_left _ _),Fin.castLE_injective _⟩
  let em:m↪Fin L:=(Fintype.equivFin m).toEmbedding.trans ⟨Fin.castLE (le_max_right _ _),Fin.castLE_injective _⟩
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
  exact ⟨V,hV,hbd⟩

/-- The matrix level max(d,e) suffices, including zero atoms. -/
theorem finite_cb_attained_level [Nonempty n][Nonempty m]
    (T:ι→Matrix m n 𝕜):
    ∃W:ι→Matrix (Fin (max (Fintype.card n) (Fintype.card m))) (Fin (max (Fintype.card n) (Fintype.card m))) 𝕜,
      (∀i,‖W i‖≤1) ∧ cbNorm T=ENNReal.ofReal ‖∑i,W i⊗ₖT i‖:=by
  classical
  choose U V hU hV hT using fun i=>actual_matrix_minimal (T i)
  obtain ⟨hCB,hA,ρ,σ,hρ,hσ,hD,hBound⟩:=actual_finite_balancing_literal U V hU hV
  have hFam : T=(fun i=>V i*(U i)ᴴ):=funext hT
  rw [←hFam] at hCB hD
  obtain ⟨W,hW,hWmass⟩:=densityMass_attained_level T ρ σ hρ hσ
  refine ⟨W,hW,le_antisymm ?_ ?_⟩
  · rw [hCB,←hD]
    exact ENNReal.ofReal_le_ofReal hWmass
  · let L:=max (Fintype.card n) (Fintype.card m)
    have hL:0<L:=lt_of_lt_of_le (Fintype.card_pos (α:=n)) (le_max_left _ _)
    exact (le_iSup (fun W:{W:ι→Matrix (Fin L) (Fin L) 𝕜//∀i,‖W i‖≤1}=>ENNReal.ofReal ‖∑i,W.1 i⊗ₖT i‖) ⟨W,hW⟩).trans
      (le_iSup (fun l:{l:ℕ//0<l}=>⨆W:{W:ι→Matrix (Fin l.1) (Fin l.1) 𝕜//∀i,‖W i‖≤1},ENNReal.ofReal ‖∑i,W.1 i⊗ₖT i‖) ⟨L,hL⟩)

end
end R450
