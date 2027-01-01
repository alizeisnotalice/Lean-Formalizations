module
public import R604.ActualParameterPolynomialSplit

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def externalSample (p:Polynomial ℝ):Finset ℝ:=
  insert (p.cauchyBound:ℝ) (insert (-(p.cauchyBound:ℝ))
    (p.roots.toFinset∪p.derivative.roots.toFinset))

theorem actual_external_sample_reduction (a:SAExpr 1)(p:Polynomial ℝ)(hp:p≠0)
    (hCut:a.realCut⊆p.roots.toFinset)(x:ℝ):
    ∃y∈externalSample p,a.holds (scalarPoint x)↔a.holds (scalarPoint y):=by
  classical
  let T:=p.roots.toFinset
  let B:ℝ:=p.cauchyBound
  have hBound:∀t∈T,|t|<B:=by
    intro t ht
    have hR:p.IsRoot t:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ht)
    have H:=Polynomial.IsRoot.norm_lt_cauchyBound hp hR
    exact_mod_cast (show ‖t‖₊ < p.cauchyBound from H)
  by_cases hx:x∈T
  · exact ⟨x,by simp [externalSample,T,hx],Iff.rfl⟩
  let L:=T.filter (·<x)
  let R:=T.filter (x<·)
  by_cases hL:L.Nonempty
  · by_cases hR:R.Nonempty
    · let l:=L.max' hL
      let r:=R.min' hR
      have hl:=Finset.mem_filter.mp (Finset.max'_mem L hL)
      have hr:=Finset.mem_filter.mp (Finset.min'_mem R hR)
      have hlRoot:p.eval l=0:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hl.1)
      have hrRoot:p.eval r=0:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hr.1)
      have hNo:∀t∈Ioo l r,t∉T:=by
        intro t ht hT
        rcases lt_trichotomy t x with h|rfl|h
        · exact ht.1.not_ge (Finset.le_max' L t (Finset.mem_filter.mpr ⟨hT,h⟩))
        · exact hx hT
        · exact ht.2.not_ge (Finset.min'_le R t (Finset.mem_filter.mpr ⟨hT,h⟩))
      obtain ⟨z,hz,hDer⟩:=exists_deriv_eq_zero (hl.2.trans hr.2)
        p.continuous.continuousOn (hlRoot.trans hrRoot.symm)
      rw [p.deriv] at hDer
      have hNZ:p.derivative≠0:=by
        intro hZero
        have hEq:=Polynomial.eq_C_of_derivative_eq_zero hZero
        have hC:p.coeff 0=0:=by rw [hEq,Polynomial.eval_C] at hlRoot;exact hlRoot
        exact hp (hEq.trans (by simp [hC]))
      have hzRoot:z∈p.derivative.roots.toFinset:=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hNZ).mpr hDer)
      have hm:z∈externalSample p:=by simp [externalSample,hzRoot]
      refine ⟨z,hm,a.same_on_cut_free_unordered ?_⟩
      intro t ht
      have H:uIcc x z⊆Ioo l r:=by
        intro u hu
        exact ⟨(lt_min hl.2 hz.1).trans_le hu.1,hu.2.trans_lt (max_lt hr.2 hz.2)⟩
      exact fun hm=>hNo t (H ht) (hCut hm)
    · refine ⟨B,by simp [externalSample,B],a.same_on_cut_free_unordered ?_⟩
      have H:∀t∈T,t<x:=by
        intro t ht
        rcases lt_trichotomy t x with h|rfl|h
        · exact h
        · exact (hx ht).elim
        · exact (hR ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      intro t ht hT
      have hLtB:t<B:=(abs_lt.mp (hBound t (hCut hT))).2
      exact (lt_min (H t (hCut hT)) hLtB).not_ge ht.1
  · refine ⟨-B,by simp [externalSample,B],a.same_on_cut_free_unordered ?_⟩
    have H:∀t∈T,x<t:=by
      intro t ht
      rcases lt_trichotomy t x with h|rfl|h
      · exact (hL ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      · exact (hx ht).elim
      · exact h
    intro t ht hT
    have hBlt:-B<t:=(abs_lt.mp (hBound t (hCut hT))).1
    exact (max_lt (H t (hCut hT)) hBlt).not_ge ht.2

theorem actual_external_exists_iff_sample (a:SAExpr 1)(p:Polynomial ℝ)(hp:p≠0)
    (hCut:a.realCut⊆p.roots.toFinset):
    (∃t:ℝ,a.holds (scalarPoint t))↔∃t∈externalSample p,a.holds (scalarPoint t):=by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,h⟩:=actual_external_sample_reduction a p hp hCut x
    exact ⟨y,hy,h.mp hx⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

end
end R604
