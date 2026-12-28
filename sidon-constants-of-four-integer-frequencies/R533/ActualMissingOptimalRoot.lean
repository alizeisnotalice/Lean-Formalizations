module
public import R533.ActualFullSupportSharpOrder

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

theorem circularDistance_lipschitz (s t:ℝ):|circularDistance s-circularDistance t|≤|s-t|:=by
  have h (a b:ℝ):circularDistance a-circularDistance b≤|a-b|:=by
    obtain ⟨q,hq⟩:=(circularDistance_isLeast b).1
    change |b-(q:ℝ)*(2*π)|=circularDistance b at hq
    have H: circularDistance a≤|a-(q:ℝ)*(2*π)|:=(circularDistance_isLeast a).2 ⟨q,rfl⟩
    have HH:|a-(q:ℝ)*(2*π)|≤|a-b|+|b-(q:ℝ)*(2*π)|:=by
      calc
        _=|(a-b)+(b-(q:ℝ)*(2*π))|:=by ring_nf
        _≤_:=abs_add_le ..
    linarith
  apply abs_le.mpr
  constructor
  · have H:=h t s;rw[abs_sub_comm t s] at H;linarith
  · exact h s t

theorem optimalRootCos_lipschitz {g:ℤ}(hg:0<g)(s t:ℝ):
    |cos (circularDistance s/(g:ℝ))-cos (circularDistance t/(g:ℝ))|≤|s-t|:=by
  have hgR:1≤(g:ℝ):=by exact_mod_cast (show 1≤g by omega)
  have H:=abs_cos_sub_cos_le (circularDistance s/(g:ℝ)) (circularDistance t/(g:ℝ))
  rw[←sub_div,abs_div,abs_of_pos (by linarith : 0<(g:ℝ))] at H
  exact H.trans ((div_le_self (abs_nonneg _) hgR).trans (circularDistance_lipschitz s t))

theorem missing_coordinate_root_exact {m:ℕ}(k b:Fin m→ℤ)(j:Fin m)(hk:k j=0)
    {g:ℤ}(hg:0<g)(hb:b j=g)(x:Fin m→ℝ)(hx:x j=0)(s:ℝ):
    ∃y:Fin m→ℝ,(∀i,i≠j→y i=x i)∧relationDot k y=relationDot k x∧
      phaseCongruent (relationDot b y) s∧cos (y j)=cos (circularDistance (s-relationDot b x)/(g:ℝ)):=by
  classical
  let d:=wrappedAngle (s-relationDot b x)
  let y:=Function.update x j (d/(g:ℝ))
  have hgR:0<(g:ℝ):=by exact_mod_cast hg
  refine ⟨y,fun i hi=>by simp[y,hi],?_,?_,?_⟩
  · unfold relationDot
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:i=j
    · simp[hi,hk]
    · simp[y,hi]
  · have H:relationDot b y=relationDot b x+d:=by
      unfold relationDot
      rw[←Finset.sum_erase_add _ _ (Finset.mem_univ j),←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have he:∑i∈Finset.univ.erase j,(b i:ℝ)*y i=∑i∈Finset.univ.erase j,(b i:ℝ)*x i:=by
        apply Finset.sum_congr rfl
        intro i hi
        simp[y,(Finset.mem_erase.mp hi).1]
      rw[he]
      simp[y,hx,hb]
      field_simp <;> ring
    rw[H]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (s-relationDot b x),?_⟩
    unfold d
    rw[wrappedAngle_eq]
    push_cast
    ring
  · simp only[y,Function.update_self,circularDistance]
    change cos (d/g)=cos (|d|/g)
    conv_lhs=>rw[←Real.cos_abs (d/(g:ℝ)),abs_div,abs_of_pos hgR]

theorem missingAverage_lower (g α s:ℝ):missingAStar g α≤missingAverage g α s:=by
  unfold missingAStar
  apply csInf_le _ (show missingAverage g α s∈range (missingAverage g α) from ⟨s,rfl⟩)
  refine ⟨-1,?_⟩
  rintro v ⟨t,rfl⟩
  unfold missingAverage
  linarith[Real.neg_one_le_cos (circularDistance (t-α)/g),Real.neg_one_le_cos (circularDistance (t+α)/g)]

end
end R533.Actual
