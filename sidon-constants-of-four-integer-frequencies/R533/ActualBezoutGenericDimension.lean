module
public import R533.ActualBezoutGenericReduction

@[expose] public section
namespace R533.Actual
open MvPolynomial Finsupp Finset
open scoped BigOperators
noncomputable section

/-- A genuine spanning bound for the quotient over the rational-function
field. The weighted perturbation is crucial: large-degree variables and
bounded-degree variables cost different powers in this dimension bound. -/
theorem bezout_generic_dimension {K ι:Type*}[Field K][Fintype ι][DecidableEq ι]
    (w d:ι→ℕ)(D:ℕ)(hw:∀i,0<w i)(hD:∀i,w i*d i=D)
    (f:ι→MvPolynomial ι K)(hf:∀i,(f i).weightedTotalDegree w≤D):
    Module.Finite (RatFunc K) (MvPolynomial ι (RatFunc K) ⧸ bezoutGenericIdeal f d)∧
    Module.finrank (RatFunc K) (MvPolynomial ι (RatFunc K) ⧸ bezoutGenericIdeal f d)≤
      ∏i,(bezoutWeightCap w d/w i+1):=by
  classical
  let F:=RatFunc K
  let J:=bezoutGenericIdeal f d
  let Q:=MvPolynomial ι F ⧸ J
  let S:={a:ι→₀ℕ|Finsupp.weight w a≤bezoutWeightCap w d}
  let hS:=Finsupp.finite_of_nat_weight_le w (fun i=>(hw i).ne') (bezoutWeightCap w d)
  haveI:Fintype S:=hS.fintype
  let v:S→Q:=fun a=>Ideal.Quotient.mk J (monomial a.1 1)
  let V:Submodule F Q:=Submodule.span F (Set.range v)
  have hPolynomial(p:MvPolynomial ι F)(H:∀a∈p.support,Ideal.Quotient.mk J (monomial a 1)∈V):
      Ideal.Quotient.mk J p∈V:=by
    rw[p.as_sum (R:=F),map_sum]
    apply Submodule.sum_mem
    intro a ha
    have he:monomial a (p.coeff a)=p.coeff a • monomial a 1:=by rw[smul_monomial,smul_eq_mul,mul_one]
    rw[he]
    change p.coeff a • Ideal.Quotient.mk J (monomial a 1)∈V
    exact V.smul_mem _ (H a ha)
  have hm(n:ℕ):∀a:ι→₀ℕ,Finsupp.weight w a=n→Ideal.Quotient.mk J (monomial a 1)∈V:=by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      by_cases hh:Finsupp.weight w a≤bezoutWeightCap w d
      · exact Submodule.subset_span ⟨⟨a,hh⟩,rfl⟩
      · obtain ⟨p,hP,hSmall⟩:=bezout_generic_reduction w d D hw hD f hf a (lt_of_not_ge hh)
        have hEq:Ideal.Quotient.mk J (monomial a 1)=Ideal.Quotient.mk J p:=Ideal.Quotient.eq.2 hP
        rw[hEq]
        exact hPolynomial p fun b hb=>ih (Finsupp.weight w b) (ha ▸ hSmall b hb) b rfl
  have hV:V=⊤:=by
    apply top_unique
    intro q _
    obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective q
    exact hPolynomial p fun a _=>hm _ a rfl
  have hVfg:V.FG:=Submodule.fg_span (Set.finite_range v)
  have hFin:Module.Finite F Q:=by
    letI : Module.Finite F (⊤ : Submodule F Q):=(Module.Finite.iff_fg).2 (hV ▸ hVfg)
    exact Module.Finite.of_surjective (Submodule.subtype (⊤ : Submodule F Q)) (fun q=>⟨⟨q,Submodule.mem_top⟩,rfl⟩)
  refine ⟨hFin,?_⟩
  have H:Module.finrank F V≤Fintype.card S:=finrank_range_le_card v
  rw[hV,finrank_top] at H
  -- The range rank bound above already counts precisely the finite monomials.
  have hCount:S.ncard≤∏i,(bezoutWeightCap w d/w i+1):=bezout_monomial_count w hw _
  rw[←Set.fintypeCard_eq_ncard S] at hCount
  exact H.trans hCount

end
end R533.Actual
