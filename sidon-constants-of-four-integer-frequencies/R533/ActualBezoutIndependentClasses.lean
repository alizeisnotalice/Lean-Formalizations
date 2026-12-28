module
public import R533.ActualBezoutNormalizeFractions
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
namespace R533.Actual
open MvPolynomial Finset
open scoped BigOperators
noncomputable section

theorem bezout_interpolation {R α:Type*}[CommRing R][Fintype α][DecidableEq α]
    (M:α→Ideal R)(hM:∀i,(M i).IsMaximal)(hInj:Function.Injective M):
    ∃v:α→R,∀i j,Ideal.Quotient.mk (M j) (v i)=if j=i then 1 else 0:=by
  classical
  have hC:Pairwise (Function.onFun IsCoprime M):=by
    intro i j hij
    haveI: (M i).IsMaximal:=hM i
    haveI: (M j).IsMaximal:=hM j
    exact Ideal.isCoprime_of_isMaximal (fun he=>hij (hInj he))
  have H(i:α):∃v:R,∀j,Ideal.Quotient.mk (M j) v=if j=i then 1 else 0:=by
    let q:(j:α)→R ⧸ M j:=fun j=>if j=i then 1 else 0
    obtain ⟨x,hx⟩:=Ideal.quotientInfToPiQuotient_surj hC q
    obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective x
    rw[Ideal.quotientInfToPiQuotient_mk] at hx
    exact ⟨v,fun j=>congrFun hx j⟩
  choose v hv using H
  exact ⟨v,hv⟩

/-- Each finite family of isolated maximal ideals in the special fiber
gives independent interpolation classes in the perturbed quotient. -/
theorem bezout_independent_classes {K ι α:Type*}[Field K][Fintype ι][DecidableEq ι]
    [Fintype α][DecidableEq α]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)(M:α→Ideal (MvPolynomial ι K))
    (hM:∀i,(M i).IsMaximal)(hMin:∀i,M i∈(Ideal.span (Set.range f)).minimalPrimes)
    (hInj:Function.Injective M):
    ∃v:α→(MvPolynomial ι (RatFunc K) ⧸ bezoutGenericIdeal f d),
      LinearIndependent (RatFunc K) v:=by
  classical
  let F:=RatFunc K
  let J:=bezoutGenericIdeal f d
  obtain ⟨p,hp⟩:=bezout_interpolation M hM hInj
  let v:α→(MvPolynomial ι F ⧸ J):=fun i=>Ideal.Quotient.mk J (MvPolynomial.map (algebraMap K F) (p i))
  refine ⟨v,Fintype.linearIndependent_iff.2 ?_⟩
  intro c hc i
  by_contra! hci
  obtain ⟨u,q,hu,hq,j,hj⟩:=bezout_normalize_fractions c ⟨i,hci⟩
  let g:MvPolynomial ι (Polynomial K):=∑a:α,MvPolynomial.C (q a)*MvPolynomial.map Polynomial.C (p a)
  have hMap:MvPolynomial.map (algebraMap (Polynomial K) F) g∈J:=by
    apply Ideal.Quotient.eq_zero_iff_mem.1
    unfold g
    rw[map_sum,map_sum]
    have H(a:α):
        Ideal.Quotient.mk J (MvPolynomial.map (algebraMap (Polynomial K) F)
          (MvPolynomial.C (q a)*MvPolynomial.map Polynomial.C (p a)))=u • (c a • v a):=by
      rw[map_mul,MvPolynomial.map_C,MvPolynomial.map_map]
      have he:(algebraMap (Polynomial K) F).comp Polynomial.C=algebraMap K F:=by
        ext z
        change algebraMap (Polynomial K) F (algebraMap K (Polynomial K) z)=_
        exact (IsScalarTower.algebraMap_apply K (Polynomial K) F z).symm
      rw[he,hq,←smul_eq_C_mul]
      change (u*c a) • v a=_
      rw[mul_smul]
    simp_rw[H,←Finset.smul_sum,hc,smul_zero]
  haveI:(M j).IsMaximal:=hM j
  have hSpec:=bezout_generic_relation_specializes f d (M j) (hMin j) g hMap
  have hG:bezoutSpec g=∑a:α,MvPolynomial.C ((q a).eval 0)*p a:=by
    unfold bezoutSpec g
    rw[map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw[map_mul,MvPolynomial.map_C,MvPolynomial.map_map]
    have he:(Polynomial.evalRingHom (0:K)).comp Polynomial.C=RingHom.id K:=by ext z;simp
    rw[he,MvPolynomial.map_id]
    rfl
  rw[hG] at hSpec
  have hZero:=Ideal.Quotient.eq_zero_iff_mem.2 hSpec
  rw[map_sum,Finset.sum_eq_single j] at hZero
  · rw[map_mul,hp j j,if_pos rfl,mul_one] at hZero
    have hMem:=Ideal.Quotient.eq_zero_iff_mem.1 hZero
    have hUnit:IsUnit (MvPolynomial.C ((q j).eval 0):MvPolynomial ι K):=(isUnit_iff_ne_zero.2 hj).map MvPolynomial.C
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hMem hUnit)
  · intro a _ haj
    rw[map_mul,hp a j,if_neg haj.symm,mul_zero]
  · simp

/-- Quantitative affine Bézout bound for any finite collection of isolated
maximal ideals, even when the original system also has positive-dimensional
components. No assumption of simple roots or smooth intersections. -/
theorem bezout_isolated_maximal_bound {K ι α:Type*}[Field K][Fintype ι][DecidableEq ι]
    [Fintype α][DecidableEq α]
    (w d:ι→ℕ)(D:ℕ)(hw:∀i,0<w i)(hD:∀i,w i*d i=D)
    (f:ι→MvPolynomial ι K)(hf:∀i,(f i).weightedTotalDegree w≤D)
    (M:α→Ideal (MvPolynomial ι K))(hM:∀i,(M i).IsMaximal)
    (hMin:∀i,M i∈(Ideal.span (Set.range f)).minimalPrimes)(hInj:Function.Injective M):
    Fintype.card α≤∏i,(bezoutWeightCap w d/w i+1):=by
  obtain ⟨hFin,hDim⟩:=bezout_generic_dimension w d D hw hD f hf
  obtain ⟨v,hv⟩:=bezout_independent_classes f d M hM hMin hInj
  letI := hFin
  exact hv.fintype_card_le_finrank.trans hDim

end
end R533.Actual
