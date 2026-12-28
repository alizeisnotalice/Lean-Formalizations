module
public import R533.ActualBezoutGenericDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section
namespace R533.Actual
open MvPolynomial Finsupp Finset
open scoped BigOperators
noncomputable section

abbrev bezoutSpec {K ι:Type*}[Field K]:MvPolynomial ι (Polynomial K)→+*MvPolynomial ι K:=
  MvPolynomial.map (Polynomial.evalRingHom 0)

theorem bezout_spec_surjective (K ι:Type*)[Field K]:
    Function.Surjective (bezoutSpec (K:=K) (ι:=ι)):=by
  apply MvPolynomial.map_surjective
  intro a
  exact ⟨Polynomial.C a,Polynomial.eval_C⟩

theorem bezout_spec_ker_le {K ι:Type*}[Field K]
    (P:Ideal (MvPolynomial ι (Polynomial K)))(hp: MvPolynomial.C Polynomial.X∈P):
    RingHom.ker (bezoutSpec (K:=K) (ι:=ι))≤P:=by
  classical
  intro p hh
  have h0:bezoutSpec p=0:=RingHom.mem_ker.mp hh
  rw[p.as_sum]
  apply Submodule.sum_mem
  intro a ha
  have hA:=congrArg (fun u:MvPolynomial ι K=>u.coeff a) h0
  change (MvPolynomial.map (Polynomial.evalRingHom 0) p).coeff a=0 at hA
  rw[coeff_map] at hA
  change (p.coeff a).eval 0=0 at hA
  have hCoeff:(p.coeff a).coeff 0=0:=by rw[Polynomial.coeff_zero_eq_eval_zero];exact hA
  obtain ⟨q,hq⟩:=Polynomial.X_dvd_iff.2 hCoeff
  rw[hq]
  have he:monomial a (Polynomial.X*q)=MvPolynomial.C Polynomial.X*monomial a q:=by
    rw[C_apply,monomial_mul_monomial,zero_add]
  rw[he]
  exact Ideal.mul_mem_right _ _ hp

def bezoutDeform {K ι:Type*}[Field K][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)(i:ι):MvPolynomial ι (Polynomial K):=
  MvPolynomial.map Polynomial.C (f i)+monomial (Finsupp.single i (d i)) Polynomial.X

theorem bezout_deform_spec {K ι:Type*}[Field K][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)(i:ι):
    bezoutSpec (bezoutDeform f d i)=f i:=by
  unfold bezoutSpec bezoutDeform
  rw[map_add,MvPolynomial.map_map,MvPolynomial.map_monomial]
  have h:(Polynomial.evalRingHom (0:K)).comp Polynomial.C=RingHom.id K:=by ext a;simp
  rw[h,MvPolynomial.map_id]
  simp

theorem bezout_deform_generic {K ι:Type*}[Field K][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)(i:ι):
    MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) (bezoutDeform f d i)=bezoutGeneric f d i:=by
  unfold bezoutDeform bezoutGeneric
  rw[map_add,MvPolynomial.map_map,MvPolynomial.map_monomial]
  congr 1

theorem bezout_deform_prime {K ι:Type*}[Field K][Fintype ι][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)
    (M:Ideal (MvPolynomial ι K))[M.IsMaximal](hM:M∈(Ideal.span (Set.range f)).minimalPrimes)
    (hHeight:(M.comap bezoutSpec).height=(Fintype.card ι:ℕ∞)+1):
    ∃P:Ideal (MvPolynomial ι (Polynomial K)),P.IsPrime∧Ideal.span (Set.range (bezoutDeform f d))≤P∧
      P≤M.comap bezoutSpec∧MvPolynomial.C Polynomial.X∉P:=by
  classical
  let A:=Ideal.span (Set.range (bezoutDeform f d))
  let N:=M.comap (bezoutSpec (K:=K) (ι:=ι))
  haveI:N.IsMaximal:=Ideal.comap_isMaximal_of_surjective _ (bezout_spec_surjective K ι)
  have hA:A≤N:=by
    apply Ideal.span_le.2
    rintro g ⟨i,rfl⟩
    change bezoutSpec (bezoutDeform f d i)∈M
    rw[bezout_deform_spec]
    exact hM.le (Ideal.subset_span ⟨i,rfl⟩)
  obtain ⟨P,hP,hPN⟩:=Ideal.exists_minimalPrimes_le hA
  haveI:P.IsPrime:=hP.isPrime
  refine ⟨P,hP.isPrime,hP.le,hPN,?_⟩
  intro hParam
  have hKer:=bezout_spec_ker_le P hParam
  let P0:=P.map (bezoutSpec (K:=K) (ι:=ι))
  haveI:P0.IsPrime:=Ideal.map_isPrime_of_surjective (bezout_spec_surjective K ι) hKer
  have h0:(Ideal.span (Set.range f))≤P0:=by
    apply Ideal.span_le.2
    rintro g ⟨i,rfl⟩
    rw[←bezout_deform_spec f d i]
    exact Ideal.mem_map_of_mem _ (hP.le (Ideal.subset_span ⟨i,rfl⟩))
  have h0M:P0≤M:=Ideal.map_le_iff_le_comap.2 hPN
  have hh:M≤P0:=hM.2 ⟨inferInstance,h0⟩ h0M
  have heq:P=N:=by
    have H:P0=M:=le_antisymm h0M hh
    unfold N
    rw[←H]
    unfold P0
    rw[Ideal.comap_map_of_surjective _ (bezout_spec_surjective K ι)]
    exact (sup_eq_left.mpr hKer).symm
  have hBound:P.height≤Fintype.card ι:=by
    let F0:=Finset.univ.image (bezoutDeform f d)
    have hS:(F0:Set (MvPolynomial ι (Polynomial K)))=Set.range (bezoutDeform f d):=by ext g;simp[F0]
    have H:P∈(Ideal.span (F0:Set (MvPolynomial ι (Polynomial K)))).minimalPrimes:=hS ▸ hP
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset H).trans (by exact_mod_cast Finset.card_image_le)
  rw[heq] at hBound
  change (M.comap bezoutSpec).height≤_ at hBound
  rw[hHeight,←ENat.coe_one,←ENat.coe_add,ENat.coe_le_coe] at hBound
  omega

end
end R533.Actual
