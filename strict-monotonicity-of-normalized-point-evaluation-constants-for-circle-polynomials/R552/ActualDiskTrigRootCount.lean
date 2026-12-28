module
public import R552.ActualCircleSymmetry
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Polynomial Set Finset
open scoped ComplexConjugate ENNReal
/-- Padded reflected polynomial at actual degree ceiling N. -/
def diskReflectedPoly (N:ℕ)(P:Polynomial ℂ):Polynomial ℂ :=
  coeffPolynomial (reverseConjCoeff (fun j:Fin (N+1)=>P.coeff j))
lemma diskReflectedPoly_degree (N:ℕ)(P:Polynomial ℂ):(diskReflectedPoly N P).natDegree≤N:=coeffPolynomial_degree _
lemma diskReflectedPoly_eval {N:ℕ}{P:Polynomial ℂ}(hP:P.natDegree≤N){z:ℂ}(hz:‖z‖=1):
    (diskReflectedPoly N P).eval z=z^N*conj (P.eval z):=by
  unfold diskReflectedPoly
  rw [coeffPolynomial_eval,reverseConjCoeff_eval _ hz,←coeffPolynomial_eval,coeffPolynomial_recover P hP]
def diskImagNumerator (N:ℕ)(T U:Polynomial ℂ):Polynomial ℂ :=
  T*diskReflectedPoly N U-diskReflectedPoly N T*U
lemma diskImagNumerator_degree {N:ℕ}{T U:Polynomial ℂ}(hT:T.natDegree≤N)(hU:U.natDegree≤N):
    (diskImagNumerator N T U).natDegree≤2*N:=by
  unfold diskImagNumerator
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le_of_le hT (diskReflectedPoly_degree N U)).trans (by omega))
    ((natDegree_mul_le_of_le (diskReflectedPoly_degree N T) hU).trans (by omega)))
lemma diskImagNumerator_eval {N:ℕ}{T U:Polynomial ℂ}(hT:T.natDegree≤N)(hU:U.natDegree≤N){z:ℂ}(hz:‖z‖=1):
    (diskImagNumerator N T U).eval z=z^N*(T.eval z*conj (U.eval z)-conj (T.eval z)*U.eval z):=by
  unfold diskImagNumerator
  rw [eval_sub,eval_mul,eval_mul,diskReflectedPoly_eval hU hz,diskReflectedPoly_eval hT hz]
  ring
lemma complex_im_div_eq_zero_iff {T U:ℂ}(hU:U≠0):
    (T/U).im=0 ↔ T*conj U-conj T*U=0:=by
  have hn : Complex.normSq U≠0:=(Complex.normSq_pos.mpr hU).ne'
  rw [Complex.div_im,←sub_div,div_eq_zero_iff,or_iff_left hn]
  constructor
  · intro h
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
       Complex.conj_re,Complex.conj_im,Complex.zero_re,Complex.zero_im] <;> nlinarith
  · intro h
    have hi:=congrArg Complex.im h
    simp only [Complex.sub_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.zero_im] at hi
    nlinarith
/-- A genuine polynomial bound on all distinct circular zeros of the imaginary
part of the rational function T/U. No trigonometric derivative bound is assumed. -/
theorem actual_rational_imaginary_circle_zeros {N:ℕ}{T U:Polynomial ℂ}
    (hT:T.natDegree≤N)(hU:U.natDegree≤N)(hf:∀z:ℂ,‖z‖=1→U.eval z≠0)
    (hn:∃z:ℂ,‖z‖=1∧(T.eval z/U.eval z).im≠0):
    ({z:ℂ|‖z‖=1 ∧ (T.eval z/U.eval z).im=0}:Set ℂ).encard≤((2*N:ℕ):ℕ∞):=by
  classical
  let P:=diskImagNumerator N T U
  have hp:P≠0:=by
    obtain ⟨z,hz,hnz⟩:=hn
    have hz0:z≠0:=by intro h; simp [h] at hz
    have hv:P.eval z≠0:=by
      rw [diskImagNumerator_eval hT hU hz]
      exact mul_ne_zero (pow_ne_zero _ hz0) (fun hh=>hnz ((complex_im_div_eq_zero_iff (hf z hz)).mpr hh))
    intro h
    simp [h] at hv
  have hs:({z:ℂ|‖z‖=1∧(T.eval z/U.eval z).im=0}:Set ℂ)⊆(↑P.roots.toFinset:Set ℂ):=by
    intro z hz
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hp]
    change (diskImagNumerator N T U).eval z=0
    rw [diskImagNumerator_eval hT hU hz.1,(complex_im_div_eq_zero_iff (hf z hz.1)).mp hz.2,mul_zero]
  calc
    _≤(↑P.roots.toFinset:Set ℂ).encard:=Set.encard_le_encard hs
    _=((P.roots.toFinset.card:ℕ):ℕ∞):=by simp
    _≤((2*N:ℕ):ℕ∞):=by
      exact_mod_cast ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans (diskImagNumerator_degree hT hU)))
end R552
