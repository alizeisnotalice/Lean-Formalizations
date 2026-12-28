module
public import R533.ActualBezoutWeightedMonomials

@[expose] public section
namespace R533.Actual
open MvPolynomial Finsupp Finset Matrix
open scoped BigOperators
noncomputable section

def bezoutGeneric {K ι:Type*}[Field K][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)(i:ι):MvPolynomial ι (RatFunc K):=
  MvPolynomial.map (algebraMap K (RatFunc K)) (f i)+
    monomial (Finsupp.single i (d i)) (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)

def bezoutGenericIdeal {K ι:Type*}[Field K][DecidableEq ι](f:ι→MvPolynomial ι K)(d:ι→ℕ):
    Ideal (MvPolynomial ι (RatFunc K)):=Ideal.span (Set.range (bezoutGeneric f d))

theorem bezout_shifted_coeff_vanish {K ι:Type*}[Field K][DecidableEq ι]
    (w:ι→ℕ)(f:MvPolynomial ι K)(B:ℕ)(hF:f.weightedTotalDegree w≤B)
    (s a:ι→₀ℕ)(h:Finsupp.weight w s+B<Finsupp.weight w a):
    (monomial s 1*f).coeff a=0:=by
  rw[coeff_monomial_mul']
  split_ifs with H
  · rw[one_mul]
    by_contra! hn
    have HH:=le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hn)
    have hEq:Finsupp.weight w (a-s)+Finsupp.weight w s=Finsupp.weight w a:=by
      rw[←map_add,tsub_add_cancel_of_le H]
    omega
  · rfl

theorem bezout_degree_map {K F ι:Type*}[Field K][Field F](g:K→+*F)(w:ι→ℕ)(f:MvPolynomial ι K):
    (MvPolynomial.map g f).weightedTotalDegree w≤f.weightedTotalDegree w:=by
  unfold weightedTotalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem bezout_generic_reduction {K ι:Type*}[Field K][Fintype ι][DecidableEq ι]
    (w d:ι→ℕ)(D:ℕ)(hw:∀i,0<w i)(hD:∀i,w i*d i=D)
    (f:ι→MvPolynomial ι K)(hf:∀i,(f i).weightedTotalDegree w≤D)
    (a:ι→₀ℕ)(ha:bezoutWeightCap w d<Finsupp.weight w a):
    ∃p:MvPolynomial ι (RatFunc K),
      monomial a 1-p∈bezoutGenericIdeal f d∧
      ∀b∈p.support,Finsupp.weight w b<Finsupp.weight w a:=by
  classical
  let F:=RatFunc K
  let t:=algebraMap (Polynomial K) F Polynomial.X
  let n:=Finsupp.weight w a
  let S:={x:ι→₀ℕ|Finsupp.weight w x=n}
  haveI:Fintype S:=(Finsupp.finite_of_nat_weight_eq w (fun i=>(hw i).ne') n).fintype
  have hd(x:S):∃i,d i≤x.1 i:=bezout_big_weight_has_divisor w d x.1 (by rw[x.2];exact ha)
  choose j hj using hd
  let e: S→(ι→₀ℕ):=fun x=>x.1-Finsupp.single (j x) (d (j x))
  have hE(x:S):e x+Finsupp.single (j x) (d (j x))=x.1:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hj x))
  have hW(x:S):Finsupp.weight w (e x)+D=n:=by
    have HH:=congrArg (Finsupp.weight w) (hE x)
    rw[map_add,Finsupp.weight_single,nsmul_eq_mul] at HH
    change Finsupp.weight w (e x)+d (j x)*w (j x)=Finsupp.weight w x.1 at HH
    rw[mul_comm (d (j x)),hD,x.2] at HH
    exact HH
  let C:Matrix S S K:=fun y x=>(monomial (e x) 1*f (j x)).coeff y.1
  let g:S→MvPolynomial ι F:=fun x=>monomial (e x) 1*bezoutGeneric f d (j x)
  let Q:Matrix S S F:=fun y x=>(g x).coeff y.1
  have hgEq(x:S):g x=MvPolynomial.map (algebraMap K F) (monomial (e x) 1*f (j x))+monomial x.1 t:=by
    unfold g bezoutGeneric
    rw[mul_add,map_mul,MvPolynomial.map_monomial]
    simp only[map_one,monomial_mul_monomial,one_mul,hE]
    rfl
  have hQ:Q=C.map (algebraMap K F)+Matrix.scalar S t:=by
    ext y x
    change (g x).coeff y.1=_
    rw[hgEq,MvPolynomial.coeff_add,coeff_map,coeff_monomial]
    have hh:y.1=x.1↔y=x:=by
      constructor
      · intro H;exact Subtype.ext H
      · rintro rfl;rfl
    change algebraMap K F (C y x)+(if y.1=x.1 then t else 0)=algebraMap K F (C y x)+Matrix.diagonal (fun _ : S=>t) y x
    simp [hh,Matrix.diagonal_apply]
  have hDet:Q.det≠0:=by rw[hQ];exact bezout_generic_matrix_det C
  have hSurj:Function.Surjective (Q.mulVec):=Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det Q).2 (isUnit_iff_ne_zero.2 hDet))
  let a0:S:=⟨a,rfl⟩
  obtain ⟨c,hc⟩:=hSurj (Pi.single a0 (1:F):S→F)
  let u:MvPolynomial ι F:=∑x:S,MvPolynomial.C (c x)*g x
  let p:MvPolynomial ι F:=monomial a 1-u
  have hMemg(x:S):g x∈bezoutGenericIdeal f d:=Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j x,rfl⟩)
  have hu:u∈bezoutGenericIdeal f d:=Submodule.sum_mem _ fun x _=>Ideal.mul_mem_left _ _ (hMemg x)
  refine ⟨p,?_,fun b hb=>?_⟩
  · have hh:monomial a 1-p=u:=by unfold p;abel
    rw[hh];exact hu
  · by_contra! hB
    have hbNC:p.coeff b≠0:=MvPolynomial.mem_support_iff.mp hb
    by_cases heq:Finsupp.weight w b=n
    · let y:S:=⟨b,heq⟩
      have hCeq:(u.coeff b)=if b=a then 1 else 0:=by
        unfold u
        simp_rw[coeff_sum,coeff_C_mul,mul_comm (c _)]
        have H:=congrFun hc y
        change (∑x:S,Q y x*c x)=(Pi.single a0 (1:F):S→F) y at H
        rw[H,Pi.single_apply]
        by_cases he:b=a
        · have H':y=a0:=Subtype.ext he
          simp[he,H']
        · have H':y≠a0:=fun H=>he (congrArg Subtype.val H)
          simp[he,H']
      apply hbNC
      unfold p
      rw[AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_monomial,hCeq,sub_self]
    · have hL:n<Finsupp.weight w b:=lt_of_le_of_ne hB (Ne.symm heq)
      have hG(x:S):(g x).coeff b=0:=by
        rw[hgEq,MvPolynomial.coeff_add,coeff_map,coeff_monomial]
        have H:=bezout_shifted_coeff_vanish w (f (j x)) D (hf _) (e x) b (by rw[hW];exact hL)
        rw[H,map_zero]
        have hh:b≠x.1:=by intro H;rw[H] at heq;exact heq x.2
        simp[hh]
      apply hbNC
      have hh:b≠a:=by intro H;rw[H] at heq;exact heq rfl
      unfold p u
      rw[AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_monomial,coeff_sum]
      simp[coeff_C_mul,hG,hh]

end
end R533.Actual
