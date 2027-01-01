module
public import R604.ActualUnivariateComponents
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
namespace R604
open Set Polynomial
open scoped Topology
noncomputable section

def sameRealSign (a b:ℝ):Prop:= (a<0↔b<0) ∧ (0<a↔0<b)

theorem sameRealSign_refl (a:ℝ):sameRealSign a a:=⟨Iff.rfl,Iff.rfl⟩

theorem sameRealSign_symm {a b:ℝ}(h:sameRealSign a b):sameRealSign b a:=⟨h.1.symm,h.2.symm⟩

theorem sameRealSign_zero_right {a b:ℝ}(h:sameRealSign a b)(ha:a=0):b=0:=by
  have h1:¬b<0:=fun hb=>by linarith [(h.1).mpr hb]
  have h2:¬0<b:=fun hb=>by linarith [(h.2).mpr hb]
  linarith [le_of_not_gt h1,le_of_not_gt h2]

theorem sameRealSign_of_between {a b t:ℝ}(h:sameRealSign a b)
    (hI:(a≤t∧t≤b)∨(b≤t∧t≤a)):sameRealSign a t:=by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hb:=h.1.mp ha
    have ht:t<0:=by rcases hI with H|H <;> linarith [H.1,H.2]
    exact ⟨iff_of_true ha ht,iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge ht.le)⟩
  · have hb:=sameRealSign_zero_right h ha
    have ht:t=0:=by rcases hI with H|H <;> linarith [H.1,H.2]
    simp [sameRealSign,ha,ht]
  · have hb:=h.2.mp ha
    have ht:0<t:=by rcases hI with H|H <;> linarith [H.1,H.2]
    exact ⟨iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge ht.le),iff_of_true ha ht⟩

/-- The full derivative sign pattern of a real polynomial is
constant between any two points realizing that same sign pattern.
Induction is on an actual degree bound, not on assumed cylindrical
decomposition or the number of roots. -/
theorem actual_polynomial_thom_sign_segment (D:ℕ)(p:Polynomial ℝ)
    (hD:p.natDegree≤D){x y:ℝ}(hxy:x≤y)
    (hSign:∀i≤D,sameRealSign ((Polynomial.derivative^[i] p).eval x)
      ((Polynomial.derivative^[i] p).eval y)):
    ∀t∈Icc x y,sameRealSign (p.eval x) (p.eval t):=by
  induction D generalizing p with
  | zero=>
    have hp:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hD)
    intro t _
    rw [hp]
    simp [sameRealSign]
  | succ D ih=>
    have hD':p.derivative.natDegree≤D:=
      (Polynomial.natDegree_derivative_le p).trans (by omega)
    have H:∀i≤D,sameRealSign ((Polynomial.derivative^[i] p.derivative).eval x)
        ((Polynomial.derivative^[i] p.derivative).eval y):=by
      intro i hi
      simpa only [Function.iterate_succ_apply] using hSign (i+1) (by omega)
    have hDer:=ih p.derivative hD' H
    have hS:=hSign 0 (by omega)
    change sameRealSign (p.eval x) (p.eval y) at hS
    intro t ht
    apply sameRealSign_of_between hS
    by_cases hp:0≤p.derivative.eval x
    · left
      have hMono:MonotoneOn p.eval (Icc x y):=by
        apply monotoneOn_of_deriv_nonneg (convex_Icc x y) p.continuous.continuousOn
          p.differentiable.differentiableOn
        intro u hu
        rw [p.deriv]
        exact le_of_not_gt (fun H=>hp.not_gt ((hDer u (interior_subset hu)).1.mpr H))
      exact ⟨hMono ⟨le_rfl,hxy⟩ ht ht.1,hMono ht ⟨hxy,le_rfl⟩ ht.2⟩
    · right
      have hAnti:AntitoneOn p.eval (Icc x y):=by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x y) p.continuous.continuousOn
          p.differentiable.differentiableOn
        intro u hu
        rw [p.deriv]
        exact le_of_lt ((hDer u (interior_subset hu)).1.mp (lt_of_not_ge hp))
      exact ⟨hAnti ht ⟨hxy,le_rfl⟩ ht.2,hAnti ⟨le_rfl,hxy⟩ ht ht.1⟩

/-- Exact Thom uniqueness for arbitrary actual real nonzero polynomials:
a real root is uniquely determined by all derivative signs through
a given degree bound. The proof covers multiple roots. -/
theorem actual_polynomial_thom_root_unique {D:ℕ}{p:Polynomial ℝ}
    (hp:p≠0)(hD:p.natDegree≤D){x y:ℝ}(hx:p.eval x=0)(hy:p.eval y=0)
    (hSign:∀i≤D,sameRealSign ((Polynomial.derivative^[i] p).eval x)
      ((Polynomial.derivative^[i] p).eval y)):
    x=y:=by
  by_contra h
  have H:∀a b:ℝ,a<b→p.eval a=0→
      (∀i≤D,sameRealSign ((Polynomial.derivative^[i] p).eval a)
        ((Polynomial.derivative^[i] p).eval b))→False:=by
    intro a b hab ha hS
    have hSeg:=actual_polynomial_thom_sign_segment D p hD hab.le hS
    have hRoots:(Ioo a b)⊆{t:ℝ|p.IsRoot t}:=by
      intro t ht
      exact sameRealSign_zero_right (hSeg t ⟨ht.1.le,ht.2.le⟩) ha
    exact hp (Polynomial.eq_zero_of_infinite_isRoot p ((Ioo_infinite hab).mono hRoots))
  rcases lt_or_gt_of_ne h with hlt|hlt
  · exact H x y hlt hx hSign
  · exact H y x hlt hy (fun i hi=>sameRealSign_symm (hSign i hi))

end
end R604
