module
public import R533.ActualBezoutIndependentClasses
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section
namespace R533.Actual
open MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

/-- A finite coordinate projection of an actual affine zero locus has no more
values than the number of minimal primes of its defining ideal. This follows
from the literal Nullstellensatz on the product of its coordinate factors; it
does not assume a priori equidimensionality or regularity. -/
theorem bezout_projected_minimal_count {K ι:Type*}[Field K][IsAlgClosed K][Fintype ι][DecidableEq ι]
    (I:Ideal (MvPolynomial ι K))(j:ι)
    (hV:{t:K|∃x∈MvPolynomial.zeroLocus K I,x j=t}.Finite):
    {t:K|∃x∈MvPolynomial.zeroLocus K I,x j=t}.ncard≤I.minimalPrimes.ncard:=by
  classical
  let V:={t:K|∃x∈MvPolynomial.zeroLocus K I,x j=t}
  let E:Finset K:=hV.toFinset
  let f:MvPolynomial ι K:=∏t∈E,(MvPolynomial.X j-MvPolynomial.C t)
  have hF:f∈I.radical:=by
    rw[←MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=K)]
    apply MvPolynomial.mem_vanishingIdeal_iff.2
    intro x hx
    have hMem:x j∈E:=hV.mem_toFinset.2 ⟨x,hx,rfl⟩
    unfold f
    rw[map_prod]
    apply Finset.prod_eq_zero hMem
    simp
  have hPick(t:V):∃P∈I.minimalPrimes,MvPolynomial.X j-MvPolynomial.C t.1∈P:=by
    obtain ⟨x,hx,hxt⟩:=t.2
    let M:=MvPolynomial.vanishingIdeal K ({x}:Set (ι→K))
    haveI:M.IsMaximal:= (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (I:=M)).2 ⟨x,rfl⟩
    have hI:I≤M:=by intro p hp;exact MvPolynomial.mem_vanishingIdeal_iff.2 (by intro y hy;rw[Set.mem_singleton_iff.1 hy];exact hx p hp)
    obtain ⟨P,hP,hPM⟩:=Ideal.exists_minimalPrimes_le hI
    have hPr:=hP.isPrime
    haveI:P.IsPrime:=hPr
    have hFp:f∈P:= (hPr.radical_le_iff.2 hP.le) hF
    obtain ⟨s,hs,hsp⟩:∃s∈E,MvPolynomial.X j-MvPolynomial.C s∈P:=
      Ideal.IsPrime.prod_mem_iff.mp hFp
    have hM: MvPolynomial.X j-MvPolynomial.C s∈M:=hPM hsp
    have hEq:=MvPolynomial.mem_vanishingIdeal_iff.1 hM x (Set.mem_singleton _)
    have hts:t.1=s:=by simpa [hxt,sub_eq_zero] using hEq
    exact ⟨P,hP,hts.symm ▸ hsp⟩
  choose P hP hRoot using hPick
  have hInj:Function.Injective P:=by
    intro t u he
    have h1:=hRoot t
    have h2:=hRoot u
    rw[←he] at h2
    have H:MvPolynomial.C (t.1-u.1)∈P t:=by
      have H':(MvPolynomial.X j-MvPolynomial.C u.1)-(MvPolynomial.X j-MvPolynomial.C t.1)∈P t:=(P t).sub_mem h2 h1
      have heq:(MvPolynomial.X j-MvPolynomial.C u.1)-(MvPolynomial.X j-MvPolynomial.C t.1)=MvPolynomial.C (t.1-u.1):=by rw[map_sub];ring
      exact heq ▸ H'
    by_contra! Hne
    have htu:t.1-u.1≠0:=sub_ne_zero.mpr (fun h=>Hne (Subtype.ext h))
    have hUnit:IsUnit (MvPolynomial.C (t.1-u.1):MvPolynomial ι K):=(isUnit_iff_ne_zero.2 htu).map MvPolynomial.C
    exact (hP t).isPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ H hUnit)
  let g:V→I.minimalPrimes:=fun t=>⟨P t,hP t⟩
  have hg:Function.Injective g:=fun t u he=>hInj (congrArg Subtype.val he)
  haveI:Fintype V:=hV.fintype
  have hFmin:I.minimalPrimes.Finite:=Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  haveI:Fintype I.minimalPrimes:=hFmin.fintype
  change V.ncard≤_
  rw[←Set.fintypeCard_eq_ncard V,←Set.fintypeCard_eq_ncard I.minimalPrimes]
  exact Fintype.card_le_of_injective g hg

end
end R533.Actual
