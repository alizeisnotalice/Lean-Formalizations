module
public import R604.HelperParamChainTreeStep

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 256
theorem actual_param_chain_tree (m n:ℕ)(hn:0<n)(fuel:ℕ):
    ∀{b D:ℕ}(P:ParamChainPrefix m n b D),n≤b+fuel→Nonempty (ParamChainTree m n b D fuel P):=by
  induction fuel with
  | zero=>
    intro b D P h
    have he:P.S=∅:=P.empty_of_depth (by omega)
    refine ⟨⟨ParamCut.empty m,[],by simp [paramTreeLeafCount],?_,?_,?_,?_⟩⟩
    · simp
    · simp
    · simp
    · intro y a c hac hI hNo
      let t:ℝ:=(a+c)/2
      have ht:t∈Ioo a c:=by dsimp [t];constructor <;> linarith
      have hx:cadTuplePoint y ![t]∈P.S:=hI ht
      rw [he] at hx
      exact hx.elim
  | succ fuel ih=>
    intro b D P h
    obtain ⟨Q⟩:=actual_param_derivative_pivot_data hn P
    let ι:=Fin n×Bool
    let R (i:ι):=Classical.choice (Q.actual_normalized_recipe i.1 i.2)
    let P':ι→ParamChainPrefix m n (b+1) (paramChainExtendBudget m n D):=fun i=>P.extend Q i.1 i.2 (R i)
    let T (i:ι):=Classical.choice (ih (P' i) (by omega))
    exact param_chain_tree_step hn P Q R T

end
end R604
