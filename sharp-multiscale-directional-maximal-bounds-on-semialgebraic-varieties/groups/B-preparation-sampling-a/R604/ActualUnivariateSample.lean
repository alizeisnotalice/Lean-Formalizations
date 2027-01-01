module
public import R604.ActualThomRootOrder
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def SAExpr.realSample (a:SAExpr 1):Finset ℝ:=
  let p:=mvToUnivariate a.cutPolynomial
  insert (p.cauchyBound:ℝ) (insert (-(p.cauchyBound:ℝ))
    (a.realCut∪p.derivative.roots.toFinset))

theorem SAExpr.realSample_card (a:SAExpr 1):
    a.realSample.card≤2*a.size*a.degree+2:=by
  let p:=mvToUnivariate a.cutPolynomial
  have hT:=a.realCut_card
  have hD:p.derivative.roots.toFinset.card≤a.size*a.degree:=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)) |>.trans
      ((mvToUnivariate_degree _).trans a.cutPolynomial_degree))
  unfold SAExpr.realSample
  calc
    _≤(insert (-(p.cauchyBound:ℝ)) (a.realCut∪p.derivative.roots.toFinset)).card+1:=
      Finset.card_insert_le _ _
    _≤(a.realCut∪p.derivative.roots.toFinset).card+2:=by
      linarith [Finset.card_insert_le (-(p.cauchyBound:ℝ)) (a.realCut∪p.derivative.roots.toFinset)]
    _≤_:=by
      have hUnion:=Finset.card_union_le a.realCut p.derivative.roots.toFinset
      nlinarith

theorem SAExpr.same_on_cut_free_unordered (a:SAExpr 1){x y:ℝ}
    (hNo:∀t∈uIcc x y,t∉a.realCut):a.holds (scalarPoint x)↔a.holds (scalarPoint y):=by
  rcases le_total x y with h|h
  · rw [uIcc_of_le h] at hNo
    exact a.same_on_cut_free h hNo
  · rw [uIcc_of_ge h] at hNo
    exact (a.same_on_cut_free h hNo).symm

/-- Exact finite sample reduction for any real one-variable Boolean
semialgebraic formula. Between successive true root cuts, a genuine
derivative root is provided by Rolle; the two unbounded cells use
the explicit Cauchy bound. No quantified point or sign-cell oracle
is assumed, and the entire sample count is polynomial. -/
theorem actual_univariate_sample_reduction (a:SAExpr 1)(x:ℝ):
    ∃y∈a.realSample,a.holds (scalarPoint x)↔a.holds (scalarPoint y):=by
  classical
  let p:=mvToUnivariate a.cutPolynomial
  let T:=a.realCut
  let B:ℝ:=p.cauchyBound
  have hp:p≠0:=mvToUnivariate_ne_zero a.cutPolynomial_ne_zero
  have hBound:∀t∈T,|t|<B:=by
    intro t ht
    have hR:p.IsRoot t:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ht)
    have H:=Polynomial.IsRoot.norm_lt_cauchyBound hp hR
    exact_mod_cast (show ‖t‖₊ < p.cauchyBound from H)
  by_cases hx:x∈T
  · exact ⟨x,by simp [SAExpr.realSample,T,hx],Iff.rfl⟩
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
      have hm:z∈a.realSample:=by simp [SAExpr.realSample,p,hzRoot]
      refine ⟨z,hm,a.same_on_cut_free_unordered ?_⟩
      intro t ht
      have H:uIcc x z⊆Ioo l r:=by
        intro u hu
        exact ⟨(lt_min hl.2 hz.1).trans_le hu.1,hu.2.trans_lt (max_lt hr.2 hz.2)⟩
      exact hNo t (H ht)
    · refine ⟨B,by simp [SAExpr.realSample,B,p],a.same_on_cut_free_unordered ?_⟩
      have H:∀t∈T,t<x:=by
        intro t ht
        rcases lt_trichotomy t x with h|rfl|h
        · exact h
        · exact (hx ht).elim
        · exact (hR ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      intro t ht hT
      have hLtB:t<B:=(abs_lt.mp (hBound t hT)).2
      exact (lt_min (H t hT) hLtB).not_ge ht.1
  · refine ⟨-B,by simp [SAExpr.realSample,B,p],a.same_on_cut_free_unordered ?_⟩
    have H:∀t∈T,x<t:=by
      intro t ht
      rcases lt_trichotomy t x with h|rfl|h
      · exact (hL ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim
      · exact (hx ht).elim
      · exact h
    intro t ht hT
    have hBlt:-B<t:=(abs_lt.mp (hBound t hT)).1
    exact (max_lt (H t hT) hBlt).not_ge ht.2

theorem actual_univariate_exists_iff_sample (a:SAExpr 1):
    (∃t:ℝ,a.holds (scalarPoint t))↔∃t∈a.realSample,a.holds (scalarPoint t):=by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,h⟩:=actual_univariate_sample_reduction a x
    exact ⟨y,hy,h.mp hx⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

end
end R604
