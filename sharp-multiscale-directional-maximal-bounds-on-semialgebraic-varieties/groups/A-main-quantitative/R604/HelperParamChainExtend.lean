module
public import R604.HelperParamChainDerivative
public import R604.HelperParamChainRestrict

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3500000

def paramChainExtendBudget (m n D:ℕ):ℕ:=
  D+paramBranchBudget m n (paramDerivativeBudget m D)+1+
  paramNormalizeBudget m n (paramDerivativeBudget m D)+paramWeightBudget m n (paramDerivativeBudget m D)

def ParamChainPrefix.extend {m n b D:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (i:Fin n)(σ:Bool)(R:ParamNormalizedRecipe Q i σ):
    ParamChainPrefix m n (b+1) (paramChainExtendBudget m n D):=by
  let B:=Q.branchExpr i σ
  let S':=B.denotation
  let P':=P.restrict B (Q.branchExpr_bound i σ).1 (Q.branchExpr_bound i σ).2 (Q.branch_subset i σ) (Q.branch_open i σ)
  let E:=paramChainExtendBudget m n D
  let Dp:=paramDerivativeBudget m D
  have hOld:D+paramBranchBudget m n Dp+1≤E:=by unfold E paramChainExtendBudget Dp;omega
  have hNew:paramNormalizeBudget m n Dp≤E:=by unfold E paramChainExtendBudget Dp;omega
  have hWeight:paramWeightBudget m n Dp≤E:=by unfold E paramChainExtendBudget Dp;omega
  let K':=max P.K (scalarLogderConstant (Dp+1))
  refine
    { S:=S'
      X:=fun j=>if j=b+1 then paramNormalized P.lastDerivative i σ else P.X j
      w:=fun j=>if j=b then paramWeight P.lastDerivative i σ else P.w j
      pivot:=fun j=>if j=b+1 then i else P.pivot j
      sign:=fun j=>if j=b+1 then paramPivotSign σ else P.sign j
      A:=fun j=>if j=b+1 then R.A else P'.A j
      W:=fun j=>if j=b then R.W else P'.W j
      hAS:=?_,hAD:=?_,hA:=?_,hWS:=?_,hWD:=?_,hW:=?_
      hOpen:=Q.branch_open i σ
      hAnalytic:=?_,hWeightAnalytic:=?_,sign_unit:=?_,pivot_value:=?_,coordinate_bound:=?_,weight_pos:=?_,deriv_eq:=?_
      K:=K',hK:=P.hK.trans (le_max_left _ _),hRel:=?_ }
  · intro j hj l
    split_ifs with h
    · exact (R.hAS l).trans hNew
    · exact (P'.hAS j (by omega) l).trans hOld
  · intro j hj l
    split_ifs with h
    · exact (R.hAD l).trans hNew
    · exact (P'.hAD j (by omega) l).trans hOld
  · intro j hj l
    split_ifs with h
    · exact R.hA l
    · exact P'.hA j (by omega) l
  · intro j hj
    split_ifs with h
    · exact R.hWS.trans hWeight
    · exact (P'.hWS j (by omega)).trans hOld
  · intro j hj
    split_ifs with h
    · exact R.hWD.trans hWeight
    · exact (P'.hWD j (by omega)).trans hOld
  · intro j hj
    split_ifs with h
    · exact R.hW
    · exact P'.hW j (by omega)
  · intro j hj l y t ht
    split_ifs with h
    · exact (R.actual_analytic y t ht).1 l
    · exact P'.hAnalytic j (by omega) l y t ht
  · intro j hj y t ht
    split_ifs with h
    · exact (R.actual_analytic y t ht).2
    · exact P'.hWeightAnalytic j (by omega) y t ht
  · intro j hj
    split_ifs with h
    · exact paramPivotSign_abs σ
    · exact P.sign_unit j (by omega)
  · intro j hj x hx
    split_ifs with h
    · obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
      have hv:v=![v 0]:=by funext j;fin_cases j;rfl
      rw [hv] at hx ⊢
      exact (R.actual_values y (v 0) hx).2.1
    · exact P'.pivot_value j (by omega) x hx
  · intro j hj x hx l
    split_ifs with h
    · obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
      have hv:v=![v 0]:=by funext j;fin_cases j;rfl
      rw [hv] at hx ⊢
      exact (R.actual_values y (v 0) hx).2.2.1 l
    · exact P'.coordinate_bound j (by omega) x hx l
  · intro j hj x hx
    split_ifs with h
    · obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
      have hv:v=![v 0]:=by funext j;fin_cases j;rfl
      rw [hv] at hx ⊢
      exact (R.actual_values y (v 0) hx).1
    · exact P'.weight_pos j (by omega) x hx
  · intro j hj y t ht l
    by_cases he:j=b
    · subst j
      simp only [if_neg (show b≠b+1 by omega),if_pos rfl]
      have H:=P.lastDerivative_at l y t ((Q.branch_subset i σ) ht)
      have Hs: P.lastDerivative l (cadTuplePoint y ![t])=
          paramWeight P.lastDerivative i σ (cadTuplePoint y ![t])*paramNormalized P.lastDerivative i σ l (cadTuplePoint y ![t]):=by
        have H0:=(R.actual_values y t ht).2.2.2
        have h:=congrArg (fun v:Ambient n=>v l) H0
        exact h
      rwa [Hs] at H
    · simp only [if_neg he,if_neg (show j≠b+1 by omega),if_neg (show j+1≠b+1 by omega)]
      exact P'.deriv_eq j (by omega) y t ht l
  · intro j hj y a c hac hI t ht
    by_cases he:j=b
    · subst j
      simp only [if_pos rfl]
      exact (R.weight_rel_on_branch y hac hI t ht).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (markerDistance_pos ht).le)
    · simp only [if_neg he]
      exact (P'.hRel j (by omega) y a c hac hI t ht).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (markerDistance_pos ht).le)

end
end R604
