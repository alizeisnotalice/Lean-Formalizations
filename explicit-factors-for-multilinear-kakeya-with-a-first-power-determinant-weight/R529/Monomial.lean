module

public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section
namespace R529
open Set Finset Filter
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

abbrev Space (n:ℕ) := EuclideanSpace ℝ (Fin n)
-- Extra symbol zero is the remaining degree; its multiplicity is the slack.
abbrev Mono (n d:ℕ) := Sym (Fin (n+1)) d
abbrev CoeffSpace (n d:ℕ) := EuclideanSpace ℝ (Mono n d)
def monoCount (n d:ℕ) : ℕ := Fintype.card (Mono n d)

lemma monomial_count (n d:ℕ):monoCount n d=(n+d).choose n:=by
  unfold monoCount
  rw [Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show n+1+d-1=n+d by omega,Nat.choose_symm_add]

lemma monoCount_pos (n d:ℕ):0<monoCount n d:=by
  letI:Nonempty (Mono n d):=⟨Sym.replicate d 0⟩
  exact Fintype.card_pos

lemma monoCount_degree_lower (n d:ℕ):d^n≤n.factorial*monoCount n d:=by
  rw [monomial_count,Nat.add_comm n d,←Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (Nat.le_succ d) n).trans (Nat.pow_succ_le_ascFactorial (d+1) n)

def monoExponent {n d:ℕ}(a:Mono n d)(i:Fin n):ℕ := (a:Multiset (Fin (n+1))).count i.succ

lemma count_mono_sum {n d:ℕ}(a:Mono n d):
    (a:Multiset (Fin (n+1))).count 0+∑i:Fin n,monoExponent a i=d:=by
  unfold monoExponent
  rw [←Fin.sum_univ_succ (fun i:Fin (n+1)=>(a:Multiset (Fin (n+1))).count i)]
  exact (Multiset.sum_count_eq_card (s:=Finset.univ) (fun _ _=>Finset.mem_univ _)).trans a.prop

lemma monoExponent_sum_le {n d:ℕ}(a:Mono n d):∑i,monoExponent a i≤d:=by
  have h:=count_mono_sum a
  omega

lemma monoExponent_injective {n d:ℕ}:Function.Injective (monoExponent (n:=n) (d:=d)):=by
  intro a b h
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  refine Fin.cases ?_ (fun j=>congrFun h j) i
  change (a:Multiset (Fin (n+1))).count 0=(b:Multiset (Fin (n+1))).count 0
  have ha:=count_mono_sum a
  have hb:=count_mono_sum b
  rw [h] at ha
  omega

def exponents {n d:ℕ}(a:Mono n d):Fin n→₀ℕ := Finsupp.equivFunOnFinite.symm (monoExponent a)

lemma exponents_apply {n d:ℕ}(a:Mono n d)(i:Fin n):exponents a i=monoExponent a i:=rfl

lemma exponents_injective {n d:ℕ}:Function.Injective (exponents (n:=n) (d:=d)):=by
  intro a b h
  apply monoExponent_injective
  exact Finsupp.equivFunOnFinite.symm.injective h

def constantMono (n d:ℕ):Mono n d := Sym.replicate d 0

lemma constantMono_exponent (n d:ℕ)(i:Fin n):monoExponent (constantMono n d) i=0:=by
  simp [monoExponent,constantMono,Sym.val_replicate,Multiset.count_replicate,Fin.succ_ne_zero]

/-- Actual total-degree polynomial evaluation in a Euclidean coefficient space. -/
def monomialValue {n d:ℕ}(x:Space n)(a:Mono n d):ℝ:=∏i:Fin n,x i^monoExponent a i

def evalVector (n d:ℕ)(x:Space n):CoeffSpace n d:=WithLp.toLp 2 (monomialValue x)

lemma evalVector_apply {n d:ℕ}(x:Space n)(a:Mono n d):evalVector n d x a=monomialValue x a:=rfl

lemma evalVector_constant (n d:ℕ)(x:Space n):evalVector n d x (constantMono n d)=1:=by
  simp [evalVector_apply,monomialValue,constantMono_exponent]

lemma evalVector_norm_ge_one (n d:ℕ)(x:Space n):1≤‖evalVector n d x‖:=by
  have h:=PiLp.norm_apply_le (evalVector n d x) (constantMono n d)
  rwa [evalVector_constant, norm_one] at h

lemma evalVector_nonzero (n d:ℕ)(x:Space n):evalVector n d x≠0:=by
  intro h
  have h1:=evalVector_norm_ge_one n d x
  rw [h,norm_zero] at h1
  norm_num at h1

lemma monomialValue_contDiff {n d:ℕ}(a:Mono n d):
    ContDiff ℝ ⊤ (fun x:Space n=>monomialValue x a):=by
  unfold monomialValue
  apply contDiff_prod
  intro i hi
  exact (contDiff_piLp_apply (p:=2) (i:=i)).pow _

lemma evalVector_contDiff (n d:ℕ):ContDiff ℝ ⊤ (evalVector n d):=by
  apply contDiff_piLp'
  intro a
  exact monomialValue_contDiff a

/-- Every coefficient vector defines a genuine multivariate polynomial. -/
def coefficientPolynomial {n d:ℕ}(c:CoeffSpace n d):MvPolynomial (Fin n) ℝ :=
  ∑a:Mono n d,MvPolynomial.monomial (exponents a) (c a)

lemma coefficientPolynomial_coeff {n d:ℕ}(c:CoeffSpace n d)(a:Mono n d):
    (coefficientPolynomial c).coeff (exponents a)=c a:=by
  classical
  rw [coefficientPolynomial,MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial,exponents_injective.eq_iff]

lemma coefficientPolynomial_nonzero {n d:ℕ}{c:CoeffSpace n d}(hc:c≠0):coefficientPolynomial c≠0:=by
  intro h
  apply hc
  ext a
  have he:=coefficientPolynomial_coeff c a
  rw [h] at he
  simpa using he.symm

lemma coefficientPolynomial_eval {n d:ℕ}(c:CoeffSpace n d)(x:Space n):
    MvPolynomial.eval (fun i=>x i) (coefficientPolynomial c)=∑a:Mono n d,c a*monomialValue x a:=by
  classical
  unfold coefficientPolynomial monomialValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  rfl

lemma coefficientPolynomial_degree {n d:ℕ}(c:CoeffSpace n d):
    (coefficientPolynomial c).totalDegree≤d:=by
  unfold coefficientPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  exact monoExponent_sum_le a

lemma evalVector_norm_bound {n d:ℕ}(x:Space n){L:ℝ}(hL:1≤L)(hx:∀i,|x i|≤L):
    ‖evalVector n d x‖^2≤(monoCount n d:ℝ)*L^(2*d):=by
  rw [PiLp.norm_sq_eq_of_L2]
  apply (Finset.sum_le_sum (g:=fun _:Mono n d=>L^(2*d)) (fun a ha=>?_)).trans
    (by simp [monoCount,nsmul_eq_mul])
  rw [evalVector_apply,Real.norm_eq_abs,monomialValue,Finset.abs_prod]
  have h:(∏i:Fin n,|x i|^monoExponent a i)≤L^d:=by
    calc
      _≤∏i:Fin n,L^monoExponent a i:=Finset.prod_le_prod₀ (fun _ _=>by positivity)
        (fun i _=>pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
      _=L^(∑i:Fin n,monoExponent a i):=by rw [Finset.prod_pow_eq_pow_sum]
      _≤L^d:=pow_le_pow_right₀ hL (monoExponent_sum_le a)
  simp_rw [abs_pow]
  calc
    _≤(L^d)^2:=pow_le_pow_left₀ (by positivity) h 2
    _ = L^(2*d):=by rw [←pow_mul,mul_comm d 2]

end
end R529
