module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace R529
open Finset Set BigOperators MvPolynomial
noncomputable section
set_option maxHeartbeats 1000000
variable {n:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

abbrev Poly (n:ℕ):=MvPolynomial (Fin n) ℝ

def monomialValues (z:ι→Fin n→ℝ)(a:Fin n→ℕ):ι→ℝ:=fun t=>∏i,z t i^(a i)

def polynomialValues (z:ι→Fin n→ℝ)(p:Poly n):ι→ℝ:=fun t=>MvPolynomial.eval (z t) p

def boundedMonomialSpan (z:ι→Fin n→ℝ)(D:Fin n→ℕ):Submodule ℝ (ι→ℝ):=
  Submodule.span ℝ (Set.range (fun b:(∀i:Fin n,Fin (D i+1))=>monomialValues z (fun i=>(b i).val)))

lemma support_degree_sum (p:Poly n){a:Fin n→₀ℕ}(ha:a∈p.support):
    (∑i:Fin n,a i)≤p.totalDegree:=by
  have H:=MvPolynomial.le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by simp)] at H
  exact H

lemma monomial_update_sum (a:Fin n→ℕ)(i:Fin n){d:ℕ}(hd:d≤a i):
    (∑j:Fin n,Function.update a i (a i-d) j)+d=∑j:Fin n,a j:=by
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have H:∑j ∈ Finset.univ.erase i,Function.update a i (a i-d) j=∑j ∈ Finset.univ.erase i,a j:=by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [H,Function.update_self]
  omega

lemma monomial_update_split (z:ι→Fin n→ℝ)(a:Fin n→ℕ)(i:Fin n){d:ℕ}(hd:d≤a i)(t:ι):
    monomialValues z a t=z t i^d*monomialValues z (Function.update a i (a i-d)) t:=by
  unfold monomialValues
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have H:∏j ∈ Finset.univ.erase i,z t j^(Function.update a i (a i-d) j)=∏j ∈ Finset.univ.erase i,z t j^(a j):=by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [H,Function.update_self,←mul_assoc,mul_comm (z t i^d),mul_assoc,←pow_add]
  congr 2
  omega

lemma monomial_values_add (z:ι→Fin n→ℝ)(a b:Fin n→ℕ)(t:ι):
    monomialValues z (fun i=>a i+b i) t=monomialValues z a t*monomialValues z b t:=by
  unfold monomialValues
  simp_rw [pow_add,Finset.prod_mul_distrib]

lemma perturbation_monomial_span (z:ι→Fin n→ℝ)(D:Fin n→ℕ)(Q:Fin n→Poly n)
    (hD:∀i,(Q i).totalDegree≤D i)(ε:ℝ)(hε:ε≠0)
    (hz:∀t i, MvPolynomial.eval (z t) (Q i)+ε*z t i^(D i+1)=0):
    ∀a:Fin n→ℕ,monomialValues z a∈boundedMonomialSpan z D:=by
  intro a
  generalize hs:∑i:Fin n,a i=M
  induction M using Nat.strong_induction_on generalizing a with
  | ind M ih=>
    by_cases h:∀i,a i≤D i
    · exact Submodule.subset_span ⟨(fun i=>⟨a i,Nat.lt_succ_of_le (h i)⟩),rfl⟩
    push_neg at h
    rcases h with ⟨i,hi⟩
    let u:=Function.update a i (a i-(D i+1))
    have hu:(∑j:Fin n,u j)+(D i+1)=M:=(monomial_update_sum a i (show D i+1≤a i by omega)).trans hs
    have hx:monomialValues z a=(-ε⁻¹)•∑s∈(Q i).support,(Q i).coeff s•monomialValues z (fun j=>u j+s j):=by
      funext t
      have H:z t i^(D i+1)=(-ε⁻¹)*MvPolynomial.eval (z t) (Q i):=by
        apply (mul_right_inj' hε).mp
        calc
          ε*z t i^(D i+1)= -MvPolynomial.eval (z t) (Q i):=by linarith only [hz t i]
          _=_:=by field_simp [hε]
      rw [monomial_update_split z a i (show D i+1≤a i by omega),H]
      change ((-ε⁻¹)*MvPolynomial.eval (z t) (Q i))*monomialValues z u t=
        (-ε⁻¹)*((∑s∈(Q i).support,(Q i).coeff s•monomialValues z (fun j=>u j+s j)) t)
      rw [MvPolynomial.eval_eq']
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomial_values_add]
      rw [mul_assoc,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      unfold monomialValues
      ring
    rw [hx]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro s hs
    apply Submodule.smul_mem
    apply ih (∑j:Fin n,(u j+s j))
    · rw [Finset.sum_add_distrib]
      have hdeg:∑j:Fin n,s j≤D i:=(support_degree_sum (Q i) hs).trans (hD i)
      omega
    · rfl

lemma polynomial_values_in_span (z:ι→Fin n→ℝ)(D:Fin n→ℕ)
    (hm:∀a:Fin n→ℕ,monomialValues z a∈boundedMonomialSpan z D)(p:Poly n):
    polynomialValues z p∈boundedMonomialSpan z D:=by
  have he:polynomialValues z p=∑a∈p.support,p.coeff a•monomialValues z (fun i=>a i):=by
    funext t
    rw [polynomialValues,MvPolynomial.eval_eq']
    simp [monomialValues,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun a ha=>Submodule.smul_mem _ _ (hm _)

lemma exists_separationIndex (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(a b:ι)(hab:b≠a):
    ∃i:Fin n,z b i≠z a i:=by
  by_contra! h
  exact hab (hinj (funext h))

def separationIndex (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(a b:ι)(hab:b≠a):Fin n:=
  Classical.choose (exists_separationIndex z hinj a b hab)

lemma separationIndex_ne (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(a b:ι)(hab:b≠a):
    z b (separationIndex z hinj a b hab)≠z a (separationIndex z hinj a b hab):=
  Classical.choose_spec (exists_separationIndex z hinj a b hab)

def separationPoly (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(a:ι):Poly n:=
  ∏b∈(Finset.univ.erase a).attach,
    let i:=separationIndex z hinj a b.val (Finset.ne_of_mem_erase b.property)
    C ((z a i-z b.val i)⁻¹)*(X i-C (z b.val i))

lemma separationPoly_delta (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(a:ι):
    polynomialValues z (separationPoly z hinj a)=Pi.single a 1:=by
  funext t
  unfold polynomialValues separationPoly
  rw [map_prod]
  by_cases ht:t=a
  · subst t
    rw [Pi.single_eq_same]
    apply Finset.prod_eq_one
    intro b hb
    simp only [map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (separationIndex_ne z hinj a b.val (Finset.ne_of_mem_erase b.property)).symm)
  · rw [Pi.single_eq_of_ne ht]
    let b:↥(Finset.univ.erase a):=⟨t,Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩⟩
    apply Finset.prod_eq_zero (Finset.mem_attach _ b)
    simp [b]

theorem actual_perturbed_root_count (z:ι→Fin n→ℝ)(hinj:Function.Injective z)(D:Fin n→ℕ)(Q:Fin n→Poly n)
    (hD:∀i,(Q i).totalDegree≤D i)(ε:ℝ)(hε:ε≠0)
    (hz:∀t i,MvPolynomial.eval (z t) (Q i)+ε*z t i^(D i+1)=0):
    Fintype.card ι≤∏i:Fin n,(D i+1):=by
  have hmono:=perturbation_monomial_span z D Q hD ε hε hz
  have hδ(t:ι):Pi.single t (1:ℝ)∈boundedMonomialSpan z D:=by
    rw [←separationPoly_delta z hinj t]
    exact polynomial_values_in_span z D hmono _
  have htop:boundedMonomialSpan z D=⊤:=by
    apply Submodule.eq_top_iff'.mpr
    intro v
    have hv:v=∑t:ι,v t•Pi.single t 1:=by
      funext x
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [hv]
    exact Submodule.sum_mem _ fun t ht=>Submodule.smul_mem _ _ (hδ t)
  have H:=finrank_le_of_span_eq_top htop
  simpa only [Module.finrank_pi,Fintype.card_pi,Fintype.card_fin] using H

end
end R529
