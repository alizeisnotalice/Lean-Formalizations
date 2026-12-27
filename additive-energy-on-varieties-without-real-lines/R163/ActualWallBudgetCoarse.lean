module

public import R163.ActualConeAvoidance
public import R163.ActualTuckerParity

/-! ## R163.ActualPureWall -/

@[expose] public section

/-! Actual principal-cut purity under a genuine finite linear normalization.
The proof uses going-down over the polynomial base and an explicit
dimension computation for a prime hypersurface. -/
namespace R163.Actual
open Set Ideal Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem prime_hypersurface_dim {n:ℕ} {p:CoordRing (n+1)} (hp:Prime p) :
    ringKrullDim (CoordRing (n+1)⧸Ideal.span {p})=(n:WithBot ℕ∞) := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  have hdeg:0<p.totalDegree := by
    by_contra h
    have h0:p.totalDegree=0 := by omega
    have he:=totalDegree_eq_zero_iff_eq_C.mp h0
    have hn: p.coeff 0≠0 := fun h=>hp.ne_zero (by rw [he,h,map_zero])
    exact hp.not_unit (he ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
  obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hp.ne_zero
  let T:=linearElimStep I c (hc 0)
  have hTi:T.IsIntegral:=linearElimStep_integral (Ideal.subset_span (mem_singleton p)) hc htop
  have hTinj:Function.Injective T := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro x hx
    have hx0:T x=0:=hx
    have hz:linearElimBaseHom I c (hc 0) x=0 := by
      apply (linearElimQuotientEquiv I c (hc 0)).injective
      simpa [T,linearElimStep] using hx0
    have hmem : Polynomial.C x∈linearElimIdeal I c (hc 0) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact hz
    unfold linearElimIdeal I at hmem
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at hmem
    by_contra hxn
    have hxne:x≠0:=fun h=>hxn (h ▸ Ideal.zero_mem _)
    have hC:Polynomial.C x≠0:=Polynomial.C_ne_zero.mpr hxne
    have hdvd:=Polynomial.natDegree_le_of_dvd hmem hC
    change (linearElimEquiv c (hc 0) p).natDegree ≤ (Polynomial.C x).natDegree at hdvd
    rw [linearElimEquiv_apply,(linearElim_top hc htop).1,Polynomial.natDegree_C] at hdvd
    omega
  exact (actual_integral_injective_dimension T.toRingHom hTi hTinj).trans (actual_polynomial_krullDim n)

theorem prime_factor_in_ideal {R:Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] (P:Ideal R) [P.IsPrime] {q:R} (h0:q≠0) (hq:q∈P) :
    ∃ p:R,Prime p ∧ p∣q ∧ p∈P := by
  let F:=UniqueFactorizationMonoid.normalizedFactors q
  have hF : F.prod∈P := by
    obtain ⟨r,hr⟩:=(UniqueFactorizationMonoid.prod_normalizedFactors h0).symm.dvd
    rw [hr]
    exact Ideal.mul_mem_right _ _ hq
  have hex : ∀ L:Multiset R,L.prod∈P→∃ p∈L,p∈P := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro hL
      simp at hL
      exact False.elim (Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr hL))
    | cons a L ih =>
      intro hL
      rw [Multiset.prod_cons] at hL
      rcases Ideal.IsPrime.mem_or_mem inferInstance hL with h|h
      · exact ⟨a,Multiset.mem_cons_self _ _,h⟩
      · obtain ⟨p,hp,hpP⟩:=ih h
        exact ⟨p,Multiset.mem_cons_of_mem hp,hpP⟩
  obtain ⟨p,hp,hpP⟩:=hex F hF
  exact ⟨p,UniqueFactorizationMonoid.prime_of_normalized_factor p hp,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp,hpP⟩

theorem principal_minprime_contract {R S:Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] {q:R} (hq:q≠0) {P:Ideal S}
    (hP:P∈(Ideal.span {algebraMap R S q}).minimalPrimes) :
    ∃ p:R,Prime p ∧ p∣q ∧ P.comap (algebraMap R S)=Ideal.span {p} := by
  haveI:P.IsPrime:=hP.1.1
  let r:=P.comap (algebraMap R S)
  haveI:r.IsPrime:=Ideal.comap_isPrime P _
  have hqr:q∈r:=hP.1.2 (Ideal.subset_span (mem_singleton _))
  obtain ⟨p,hp,hpq,hpr⟩:=prime_factor_in_ideal r hq hqr
  let I:=Ideal.span ({p}:Set R)
  haveI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hIr:I≤r:=Ideal.span_le.mpr (by intro x hx; rw [mem_singleton_iff.mp hx]; exact hpr)
  haveI:P.LiesOver r:=⟨rfl⟩
  obtain ⟨Q,hQP,hQp,hQc⟩:=Ideal.exists_ideal_le_liesOver_of_le (p:=I) (q:=r) P hIr
  have hqI:q∈I:=Ideal.mem_span_singleton.mpr hpq
  have hqQ:algebraMap R S q∈Q:=by
    change q∈Q.under R
    rw [←Q.over_def I]
    exact hqI
  have hPQ:P≤Q:=hP.2 ⟨hQp,Ideal.span_le.mpr (by intro x hx; rw [mem_singleton_iff.mp hx]; exact hqQ)⟩ hQP
  have hQE:Q=P:=le_antisymm hQP hPQ
  refine ⟨p,hp,hpq,?_⟩
  rw [←hQE]
  exact (Q.over_def I).symm

theorem finite_normalization_minprime_dim {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (g:CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V))
    (hgi:Function.Injective g) (hgin:g.IsIntegral) {q:CoordRing (k+1)} (hq:q≠0)
    {P:Ideal (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)} (hP:P∈(Ideal.span {g q}).minimalPrimes) :
    ringKrullDim ((CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)⧸P)=(k:WithBot ℕ∞) := by
  let R:=CoordRing (k+1)
  let S:=CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V
  letI : (MvPolynomial.vanishingIdeal ℂ V).IsPrime:=hV.2
  letI : IsDomain S:=Ideal.Quotient.isDomain _
  letI : Algebra R S:=g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=R) (A:=S) (fun a=>(g.commutes a).symm)
  letI : NoZeroSMulDivisors R S:=⟨fun {r x} h=>by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun hr=>hgi (hr.trans (map_zero (algebraMap R S)).symm)) id⟩
  letI : Algebra.IsIntegral R S:=⟨hgin⟩
  letI : Algebra.FiniteType R S:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  letI : Module.Finite R S:=Algebra.IsIntegral.finite
  letI : Algebra.HasGoingDown R S:=actual_goingDown_integrallyClosed R S
  letI : StrongNormalizationMonoid R:=UniqueFactorizationMonoid.normalizationMonoid
  haveI : P.IsPrime:=hP.1.1
  obtain ⟨p,hp,hpq,hcomp⟩:=principal_minprime_contract (R:=R) (S:=S) hq hP
  let f:=Ideal.quotientMap P (algebraMap R S) le_rfl
  have hfi:Function.Injective f:=algebraMap_quotient_injective
  have hfint:f.IsIntegral:=hgin.quotient
  have he:=actual_integral_injective_dimension (R:=R⧸P.comap (algebraMap R S)) (S:=S⧸P) f hfint hfi
  change ringKrullDim (S⧸P)=ringKrullDim (R⧸P.comap (algebraMap R S)) at he
  rw [he,hcomp]
  exact prime_hypersurface_dim hp

end
end R163.Actual

end

/-! ## R163.ActualWallPurityGeometry -/

@[expose] public section

/-! The actual set-theoretic wall of the chosen finite linear normalization
is the finite union of its genuine pure codimension-one prime components.
This is stronger than a dimension inequality, not a degree-sum theorem. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem normalization_aeval_eq {n k:ℕ} {V:Set (ComplexCoords n)}
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M:Fin k→RealCoords n)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (Q:CoordRing k) : g Q=Ideal.Quotient.mk _ (realLinearPullback M Q) := by
  have H:g=(Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ V)).comp (MvPolynomial.aeval (fun i=>realLinearForm (M i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact hg i
  exact congrArg (fun f:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)=>f Q) H

theorem prime_quotient_comap_dimension {n:ℕ} (I:Ideal (CoordRing n)) (P:Ideal (CoordRing n⧸I))
    (hP:P.IsPrime) :
    ringKrullDim (CoordRing n⧸P.comap (Ideal.Quotient.mk I))=
      ringKrullDim ((CoordRing n⧸I)⧸P) := by
  let f:CoordRing n→+*((CoordRing n⧸I)⧸P):=(Ideal.Quotient.mk P).comp (Ideal.Quotient.mk I)
  have hf:Function.Surjective f:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have he:RingHom.ker f=P.comap (Ideal.Quotient.mk I) := by
    ext x
    change Ideal.Quotient.mk P (Ideal.Quotient.mk I x)=0 ↔ Ideal.Quotient.mk I x∈P
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [←he]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)

theorem wall_zeroLocus_comap {n k:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M:Fin k→RealCoords n)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) (q:MvPolynomial (Fin k) ℝ) :
    actualWall V (complexMatrixProjection M) q=
      MvPolynomial.zeroLocus ℂ ((Ideal.span {g (MvPolynomial.map Complex.ofRealHom q)}).comap (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V))) := by
  let I:=MvPolynomial.vanishingIdeal ℂ V
  let F:=realLinearPullback M (MvPolynomial.map Complex.ofRealHom q)
  let J:=Ideal.span ({g (MvPolynomial.map Complex.ofRealHom q)}:Set (CoordRing n⧸I))
  have hgq:g (MvPolynomial.map Complex.ofRealHom q)=Ideal.Quotient.mk I F:=normalization_aeval_eq g M hg _
  have hJ:J=(Ideal.span ({F}:Set (CoordRing n))).map (Ideal.Quotient.mk I) := by
    unfold J
    rw [Ideal.map_span,Set.image_singleton,hgq]
  have hpre:J.comap (Ideal.Quotient.mk I)=Ideal.span {F}⊔I := by
    rw [hJ,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  change actualWall V (complexMatrixProjection M) q=MvPolynomial.zeroLocus ℂ (J.comap (Ideal.Quotient.mk I))
  rw [hpre]
  ext x
  change x∈V ∧ MvPolynomial.eval (complexMatrixProjection M x) (MvPolynomial.map Complex.ofRealHom q)=0 ↔
    x∈MvPolynomial.zeroLocus ℂ (Ideal.span {F}⊔I)
  rw [←realLinearPullback_eval]
  change x∈V ∧ MvPolynomial.eval x F=0 ↔ _
  constructor
  · rintro ⟨hx,hFx⟩
    have h1:Ideal.span {F}≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
      intro p hp
      rw [mem_singleton_iff.mp hp]
      change F∈MvPolynomial.vanishingIdeal ℂ {x}
      rw [mem_complex_point_ideal]
      exact hFx)
    have h2:I≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n)):=MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (singleton_subset_iff.mpr hx)
    exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (sup_le h1 h2) (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x))
  · intro hx
    have hVx : x∈MvPolynomial.zeroLocus ℂ I := MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_right hx
    have hFx : x∈MvPolynomial.zeroLocus ℂ (Ideal.span ({F}:Set (CoordRing n))) := MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_left hx
    exact ⟨hV.symm ▸ hVx,hFx F (Ideal.subset_span (mem_singleton F))⟩

theorem actual_wall_pure_cover {n k:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V)
    (g:CoordRing (k+1)→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M:Fin (k+1)→RealCoords n)
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) :
    ∃ (m:ℕ) (W:Fin m→Set (ComplexCoords n)),
      actualWall V (complexMatrixProjection M) q=⋃ i,W i ∧
      ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(k:WithBot ℕ∞) ∧
        ∀ j:Fin m,i≠j→¬W i⊆W j := by
  let I:=MvPolynomial.vanishingIdeal ℂ V
  let S:=CoordRing n⧸I
  let Q:=MvPolynomial.map Complex.ofRealHom q
  have hQ:Q≠0 := fun h=>hq (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa [Q] using h))
  let J:=Ideal.span ({g Q}:Set S)
  let f:=Ideal.Quotient.mk I
  let hfin:=Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  let T:=hfin.toFinset
  let P:=fun i:Fin T.card=>(T.equivFin.symm i).val
  let W:=fun i:Fin T.card=>MvPolynomial.zeroLocus ℂ ((P i).comap f)
  have hP:∀ i,P i∈J.minimalPrimes:=fun i=>hfin.mem_toFinset.mp (T.equivFin.symm i).2
  have hW:actualWall V (complexMatrixProjection M) q=MvPolynomial.zeroLocus ℂ (J.comap f):=wall_zeroLocus_comap hV.1 g M hg q
  refine ⟨T.card,W,?_,?_⟩
  · rw [hW]
    ext x
    constructor
    · intro hx
      let K:=MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n))
      haveI : K.IsMaximal:=inferInstance
      have hJK:J.comap f≤K:=fun p hp=>by
        rw [mem_complex_point_ideal]
        exact hx p hp
      have hIK : I≤K := by
        apply le_trans _ hJK
        intro a ha
        change f a∈J
        rw [show f a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact J.zero_mem
      let K':=K.map f
      haveI : K'.IsPrime:=Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker];exact hIK)
      have hK' : K'.comap f=K:=by
        unfold K'
        rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr hIK]
      have hJK':J≤K' := by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact Ideal.mem_map_of_mem f (hJK hz)
      obtain ⟨P',hP',hPK⟩:=Ideal.exists_minimalPrimes_le hJK'
      let i:=T.equivFin ⟨P',hfin.mem_toFinset.mpr hP'⟩
      have he:P i=P':=by simp [P,i]
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈MvPolynomial.zeroLocus ℂ ((P i).comap f)
      rw [he]
      apply MvPolynomial.zeroLocus_anti_mono (K := ℂ) (Ideal.comap_mono hPK)
      rw [hK']
      exact MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x)
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (Ideal.comap_mono ((hP i).1.2)) hi
  · intro i
    haveI:(P i).IsPrime:=(hP i).1.1
    haveI:((P i).comap f).IsPrime:=Ideal.comap_isPrime (P i) f
    have hi : MvPolynomial.vanishingIdeal ℂ (W i)=(P i).comap f := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
    refine ⟨⟨actual_zeroLocus_algebraic _,hi.symm ▸ inferInstance⟩,?_,?_⟩
    · change ringKrullDim (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (W i))=_
      rw [hi,prime_quotient_comap_dimension I (P i) (hP i).1.1]
      exact finite_normalization_minprime_dim hV g hgi hgin hQ (hP i)
    · intro j hij he
      have hsub:=MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) he
      haveI:(P j).IsPrime:=(hP j).1.1
      rw [hi,MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _] at hsub
      have hcomp:P j≤P i:=by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact hsub hz
      have heq:P i=P j:=le_antisymm ((hP i).2 (hP j).1 hcomp) hcomp
      apply hij
      apply T.equivFin.symm.injective
      exact Subtype.ext heq

end
end R163.Actual

end

/-! ## R163.ActualMonicProjectionGeometry -/

@[expose] public section

/-! Geometry of the actual chosen monic-elimination projection.
The image of a genuine irreducible component is algebraic, irreducible,
and of exactly the original dimension. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def elimRows {n:ℕ} (c:RealCoords (n+1)) : Fin n→RealCoords (n+1) :=
  fun j=>elimLiftRow c (fun i=>if i=j then 1 else 0)

theorem elimRows_projection {n:ℕ} (c:RealCoords (n+1)) :
    complexMatrixProjection (elimRows c)=hypersurfaceFiberLine c := by
  apply LinearMap.ext
  intro x
  funext j
  change (∑ i:Fin (n+1),(elimRows c j i:ℂ)*x i)=x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0
  rw [Fin.sum_univ_succ]
  simp only [elimRows,elimLiftRow,Fin.cons_zero,Fin.cons_succ]
  have h1 : ∑ i:Fin n,(if i=j then (1:ℝ) else 0)*c i.succ/c 0=c j.succ/c 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne; simp [hne]
    · simp
  have h2 : ∑ i:Fin n,Complex.ofReal (if i=j then (1:ℝ) else 0)*x i.succ=x j.succ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne; simp [hne]
    · simp
  rw [h1,h2]
  push_cast
  ring

theorem linearElimStep_rows {n:ℕ} (V:Set (ComplexCoords (n+1))) (c:RealCoords (n+1))
    (hc:c 0≠0) (i:Fin n) :
    linearElimStep (MvPolynomial.vanishingIdeal ℂ V) c hc (MvPolynomial.X i)=Ideal.Quotient.mk _
      (realLinearForm (elimRows c i)) := by
  rw [←realLinearForm_basis i,linearElimStep_form]
  rfl

theorem actual_monic_projection_image {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    {F:CoordRing (n+1)} (hF:F∈MvPolynomial.vanishingIdeal ℂ V) (c:RealCoords (n+1))
    (hc:∀ i,c i≠0) (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0) :
    IsIrreducibleAlgebraic ((hypersurfaceFiberLine c) '' V) ∧
      complexDimension ((hypersurfaceFiberLine c) '' V)=(d:WithBot ℕ∞) := by
  let I:=MvPolynomial.vanishingIdeal ℂ V
  letI : I.IsPrime:=hV.2
  letI : IsDomain (CoordRing (n+1)⧸I):=Ideal.Quotient.isDomain I
  let g:=linearElimStep I c (hc 0)
  have hg:g.IsIntegral:=linearElimStep_integral hF hc htop
  let J:=RingHom.ker g.toRingHom
  haveI:J.IsPrime:=by
    unfold J
    rw [RingHom.ker_eq_comap_bot]
    haveI : (⊥:Ideal (CoordRing (n+1)⧸I)).IsPrime:=(by infer_instance)
    exact Ideal.comap_isPrime ⊥ _
  have himage:(hypersurfaceFiberLine c) '' V=MvPolynomial.zeroLocus ℂ J := by
    rw [←elimRows_projection]
    exact integral_linear_image_eq_kernelZeroLocus hV.1 g (elimRows c) (linearElimStep_rows V c (hc 0)) hg
  have hvi:MvPolynomial.vanishingIdeal ℂ ((hypersurfaceFiberLine c) '' V)=J := by
    rw [himage]
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
  refine ⟨⟨himage.symm ▸ actual_zeroLocus_algebraic _,hvi.symm ▸ inferInstance⟩,?_⟩
  let φ:=Ideal.kerLiftAlg g
  have hφcomp : φ.comp (Ideal.Quotient.mkₐ ℂ J)=g := by ext; rfl
  have hφint : φ.IsIntegral := by
    have H : (φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral := by rw [hφcomp];exact hg
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  have hd':=actual_integral_injective_dimension φ.toRingHom hφint (Ideal.kerLiftAlg_injective g)
  change ringKrullDim (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ ((hypersurfaceFiberLine c) '' V))=_
  rw [hvi]
  exact hd'.symm.trans hd

end
end R163.Actual

end

/-! ## R163.ActualComponentEquationBound -/

@[expose] public section

/-! Effective, coefficient-independent equations for every component of
a pure-dimensional bounded-degree complex algebraic set. Unlike the
exact Bezout budget, this deliberately retains a coarse tower exponent
depending only on the ambient dimension, enough for polynomial losses. -/
namespace R163.Actual
open Set Polynomial MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def PureSystemCover {n m r d:ℕ} (P:Fin m → CoordRing n) (W:Fin r→Set (ComplexCoords n)) : Prop :=
  systemZeros P=⋃ i,W i ∧ ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(d:WithBot ℕ∞)

theorem pure_system_nonzero {n m r d:ℕ} {P:Fin m → CoordRing n} {W:Fin r→Set (ComplexCoords n)}
    (h:PureSystemCover (d:=d) P W) (hd:d<n) : ∃ i,P i≠0 := by
  by_contra hn
  push_neg at hn
  choose Q hQ hval using fun i=>actual_irred_image_polynomial (h.2 i).1 (h.2 i).2 hd (LinearMap.id:ComplexCoords n→ₗ[ℂ]ComplexCoords n)
  let F:=∏ i:Fin r,Q i
  have hf:F≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hQ i)
  apply hf
  apply complexPoly_eq_zero_of_real_eval
  intro x
  have hmem:realEmbed x∈systemZeros P:=by simp [systemZeros,hn]
  rw [h.1,mem_iUnion] at hmem
  obtain ⟨i,hi⟩:=hmem
  unfold F
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hval i _ hi)

theorem irred_nonempty_actual {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V) :
    V.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at hV
  exact hV.2.ne_top (MvPolynomial.vanishingIdeal_empty (k := ℂ) (K := ℂ))

theorem member_equation_positive_degree {n m r d:ℕ} {P:Fin m → CoordRing n} {W:Fin r→Set (ComplexCoords n)}
    (h:PureSystemCover (d:=d) P W) (j:Fin r) {i:Fin m} (hi:P i≠0) : 0<(P i).totalDegree := by
  by_contra hn
  have h0:(P i).totalDegree=0:=by omega
  have hC:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  obtain ⟨x,hx⟩:=irred_nonempty_actual (h.2 j).1
  have hxP:x∈systemZeros P := by rw [h.1];exact mem_iUnion.mpr ⟨j,hx⟩
  have H:=hxP i
  rw [hC,MvPolynomial.eval_C] at H
  apply hi
  rw [hC,H,map_zero]

theorem projected_pure_cover {n m r d:ℕ} {P:Fin m → CoordRing (n+1)}
    {W:Fin r→Set (ComplexCoords (n+1))} (h:PureSystemCover (d:=d) P W)
    (i:Fin m) (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (P i).totalDegree (P i))≠0)
    {m':ℕ} {Q:Fin m' → CoordRing n}
    (hproj:(hypersurfaceFiberLine c) '' systemZeros P=systemZeros Q) :
    PureSystemCover (d:=d) Q (fun j=>(hypersurfaceFiberLine c) '' W j) := by
  constructor
  · rw [←hproj,h.1,Set.image_iUnion]
  · intro j
    have hp : P i∈MvPolynomial.vanishingIdeal ℂ (W j) := by
      intro z hz
      have hzP:z∈systemZeros P := by rw [h.1];exact mem_iUnion.mpr ⟨j,hz⟩
      exact hzP i
    exact actual_monic_projection_image (h.2 j).1 (h.2 j).2 hp c hc htop

/-- True separating equation of each genuine irreducible component of a
pure-dimensional union, degree at most D^(2^n). No component equation
or degree bound is assumed. The cone polynomial preserves the target
exterior point throughout all successive eliminated coordinates. -/
theorem pure_component_separation (n d m r D:ℕ) (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (j:Fin r) (x:ComplexCoords n) (hx:x∉W j) :
    ∃ F:CoordRing n,F.totalDegree≤D^(2^n) ∧ F∈MvPolynomial.vanishingIdeal ℂ (W j) ∧ MvPolynomial.eval x F≠0 := by
  induction n generalizing d m r D with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,hi⟩:=pure_system_nonzero hW hd
    have hPi_pos:=member_equation_positive_degree hW j hi
    have hPd : P i∈MvPolynomial.vanishingIdeal ℂ (W j) := by
      intro z hz
      have hzP:z∈systemZeros P := by rw [hW.1];exact mem_iUnion.mpr ⟨j,hz⟩
      exact hzP i
    by_cases he:d=n
    · have hdim: ringKrullDim (CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ (W j))=(n:WithBot ℕ∞):=by
        change complexDimension (W j)=_
        rw [(hW.2 j).2,he]
      obtain ⟨f,hf,hfI⟩:=codim_one_prime_principal (hW.2 j).1.2 hdim
      have hfdeg:f.totalDegree≤D := by
        rw [hfI,Ideal.mem_span_singleton] at hPd
        obtain ⟨b,hb⟩:=hPd
        have hbn:b≠0:=fun h=>hi (by rw [hb,h,mul_zero])
        have H:=hP i
        rw [hb,totalDegree_mul_of_isDomain hf.ne_zero hbn] at H
        omega
      refine ⟨f,hfdeg.trans ?_,hfI.symm ▸ Ideal.subset_span (mem_singleton f),?_⟩
      · have hh:1≤(2:ℕ)^(n+1):=Nat.one_le_pow _ _ (by decide)
        simpa using Nat.pow_le_pow_right hD hh
      · intro hf0
        apply hx
        rw [(hW.2 j).1.1,hfI,complex_zeroLocus_span]
        intro p hp
        rw [mem_singleton_iff.mp hp]
        exact hf0
    · have hdn:d+1<n+1 := by omega
      obtain ⟨c,hc,htop,hx'⟩:=actual_avoiding_monic_direction (hW.2 j).1 (hW.2 j).2 hdn hx hi
      obtain ⟨m',Q,hproj,hQ,hfiber⟩:=system_projection_direction D hP i hi hPi_pos c hc htop
      let W':Fin r→Set (ComplexCoords n):=fun l=>(hypersurfaceFiberLine c) '' W l
      have hW':PureSystemCover (d:=d) Q W' :=
        projected_pure_cover hW i c hc htop hproj
      obtain ⟨f,hf,hfI,hfx⟩:=ih d m' r (D^2) (by omega) (Nat.succ_le_of_lt (pow_pos (by omega :0<D) 2)) Q hQ W' hW' j _ hx'
      let F:=realLinearPullback (elimRows c) f
      refine ⟨F,(realLinearPullback_degree _ _).trans ?_,?_,?_⟩
      · rw [pow_succ (2:ℕ) n, Nat.mul_comm (2^n) 2]
        rw [←pow_mul] at hf
        exact hf
      · intro z hz
        change MvPolynomial.eval z (realLinearPullback (elimRows c) f) = 0
        rw [realLinearPullback_eval,elimRows_projection]
        exact hfI _ ⟨z,hz,rfl⟩
      · unfold F
        rw [realLinearPullback_eval,elimRows_projection]
        exact hfx

theorem pure_component_equations (n d m r D:ℕ) (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W) (j:Fin r) :
    ∃ (m':ℕ) (Q:Fin m' → CoordRing n),W j=systemZeros Q ∧ ∀ i,(Q i).totalDegree≤D^(2^n) := by
  let S:={F:CoordRing n|F.totalDegree≤D^(2^n) ∧ F∈MvPolynomial.vanishingIdeal ℂ (W j)}
  obtain ⟨m',Q,hQ,hQeq⟩:=finite_equations_subfamily S
  refine ⟨m',Q,?_,fun i=>(hQ i).1⟩
  change W j={x|∀ i,MvPolynomial.eval x (Q i)=0}
  rw [←hQeq]
  ext x
  constructor
  · intro hx p hp
    exact hp.2 x hx
  · intro hx
    by_contra hn
    obtain ⟨F,hF,hFI,hFx⟩:=pure_component_separation n d m r D hd hD P hP W hW j x hn
    exact hFx (hx F ⟨hF,hFI⟩)

end
end R163.Actual

end

/-! ## R163.ActualPowerZeroBound -/

@[expose] public section

/-! Elementary, degree-sharp power basis bound for systems
with pure powers plus lower-total-degree remainder. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def fullEvaluation {n : ℕ} (T : Finset (ComplexCoords n)) :
    CoordRing n →ₗ[ℂ] (T→ℂ) where
  toFun P x := MvPolynomial.eval x.val P
  map_add' x y := by ext a; simp
  map_smul' c x := by ext a; simp [Algebra.smul_def]

theorem fullEvaluation_surjective {n : ℕ} (T : Finset (ComplexCoords n)) :
    Function.Surjective (fullEvaluation T) := by
  intro f
  obtain ⟨p,hp⟩ := finiteEvaluation_surjective T (N:=T.card) le_rfl f
  exact ⟨p.val,hp⟩

abbrev powerBasisIndex (n K : ℕ) := Fin n → Fin K

def powerBasisPoly {n K : ℕ} (b : powerBasisIndex n K) : CoordRing n :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (b i:ℕ))) 1

/-- No finite-zero-set or genericity assumption needed. -/
theorem power_system_finite_bound {n K : ℕ} (hK:0<K) (Q : Fin n → CoordRing n)
    (hQ:∀ i,(Q i).totalDegree<K)
    (T:Finset (ComplexCoords n))
    (hT:∀ x∈T,∀ i,x i^K=MvPolynomial.eval x (Q i)) : T.card≤K^n := by
  classical
  let E:=fullEvaluation T
  let f:powerBasisIndex n K→(T→ℂ):=fun b=>E (powerBasisPoly b)
  let L:=Submodule.span ℂ (Set.range f)
  have hmem:∀ P:CoordRing n,E P∈L := by
    have H : ∀ D:ℕ,∀ P:CoordRing n,P.totalDegree≤D→E P∈L := by
      intro D
      induction D using Nat.strong_induction_on with
      | ind D ih =>
        intro P hP
        rw [←P.support_sum_monomial_coeff, map_sum]
        apply Submodule.sum_mem
        intro m hm
        rw [show MvPolynomial.monomial m (P.coeff m) =
          P.coeff m • MvPolynomial.monomial m (1:ℂ) by rw [smul_monomial,smul_eq_mul,mul_one]]
        rw [map_smul]
        apply Submodule.smul_mem
        by_cases hmK:∀ i,m i<K
        · let b:powerBasisIndex n K:=fun i=>⟨m i,hmK i⟩
          apply Submodule.subset_span
          refine ⟨b,congrArg E ?_⟩
          unfold powerBasisPoly
          congr 1
          ext i
          simp [b]
        · push_neg at hmK
          obtain ⟨i,hi⟩:=hmK
          let u:=m-Finsupp.single i K
          have he:u+Finsupp.single i K=m := by
            ext j
            by_cases hj:j=i
            · subst j
              simp [u,Finsupp.sub_apply,Finsupp.add_apply, Nat.sub_add_cancel hi]
            · simp [u,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne hj]
          have hsum: (∑ j:Fin n,u j)+K=∑ j:Fin n,m j := by
            have h:=congrArg (fun v : Fin n→₀ℕ => ∑ j:Fin n,v j) he
            simpa [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply] using h
          have heu: u.sum (fun _ e=>e)=∑ j:Fin n,u j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
          have hem: m.sum (fun _ e=>e)=∑ j:Fin n,m j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
          have hmd:=le_totalDegree hm
          rw [hem] at hmd
          let R:CoordRing n:=MvPolynomial.monomial u 1 * Q i
          have hR:R.totalDegree<D:=by
            have h:=totalDegree_mul (MvPolynomial.monomial u (1:ℂ)) (Q i)
            rw [totalDegree_monomial _ one_ne_zero,heu] at h
            have hqi:=hQ i
            change R.totalDegree≤_ at h
            omega
          have hEA:E (MvPolynomial.monomial m 1)=E R := by
            funext x
            change MvPolynomial.eval x.val (MvPolynomial.monomial m 1)=MvPolynomial.eval x.val R
            rw [←he,show MvPolynomial.monomial (u+Finsupp.single i K) (1:ℂ)=
                MvPolynomial.monomial u 1 * MvPolynomial.monomial (Finsupp.single i K) 1 by rw [monomial_mul,mul_one]]
            rw [show R=MvPolynomial.monomial u 1 * Q i from rfl,map_mul,map_mul]
            congr 1
            rw [MvPolynomial.eval_monomial,Finsupp.prod_single_index (by simp),one_mul]
            exact hT x.val x.2 i
          rw [hEA]
          exact ih R.totalDegree hR R le_rfl
    exact fun P=>H _ P le_rfl
  have htop:L=⊤:=by
    apply top_unique
    intro v _
    obtain ⟨P,rfl⟩:=fullEvaluation_surjective T v
    exact hmem P
  have hcard:=finrank_range_le_card (R:=ℂ) f
  change Module.finrank ℂ L≤_ at hcard
  rw [htop,finrank_top,Module.finrank_pi,Fintype.card_coe] at hcard
  simpa [powerBasisIndex,Fintype.card_fun] using hcard

end
end R163.Actual

end

/-! ## R163.ActualControlledProjection -/

@[expose] public section

/-! A common actual real-linear finite normalization for a pure-dimensional
system, retaining controlled equations of an arbitrary sub-system. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem actual_vanishingIdeal_univ (n:ℕ):MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n))=⊥ := by
  ext p
  constructor
  · intro hp
    rw [Ideal.mem_bot]
    apply complexPoly_eq_zero_of_real_eval
    intro x
    exact hp _ (mem_univ _)
  · intro hp
    rw [Ideal.mem_bot] at hp
    rw [hp]
    exact Ideal.zero_mem _

theorem actual_full_dim_univ {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (hd:complexDimension V=(n:WithBot ℕ∞)):V=univ := by
  have hU:IsIrreducibleAlgebraic (univ:Set (ComplexCoords n)):=by
    refine ⟨?_,?_⟩
    · change (univ:Set (ComplexCoords n))=MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ univ)
      rw [actual_vanishingIdeal_univ,MvPolynomial.zeroLocus_bot]
      rfl
    · rw [actual_vanishingIdeal_univ]
      exact (by infer_instance)
  have hdim:complexDimension (univ:Set (ComplexCoords n))=(n:WithBot ℕ∞):=by
    change ringKrullDim (CoordRing n ⧸ MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n)))=_
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
  by_cases he:V=univ
  · exact he
  · have hsub:V ⊂ univ := ⟨subset_univ _,fun h=>he (eq_univ_of_univ_subset h)⟩
    have h:=proper_dimension_drop hU hV hsub
    rw [hd,hdim] at h
    exfalso
    have h' : ((n+1:ℕ):WithBot ℕ∞)≤(n:WithBot ℕ∞):=by exact_mod_cast h
    have h'':n+1≤n:=by exact_mod_cast h'
    omega

theorem complexMatrixProjection_identity (n:ℕ):
    complexMatrixProjection (fun i j:Fin n=>if j=i then 1 else 0)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin n,Complex.ofReal (if j=i then 1 else 0)*x j)=x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji;simp [hji]
  · simp

theorem complexMatrixProjection_lift {n d:ℕ} (c:RealCoords (n+1)) (M:Fin d→RealCoords n):
    complexMatrixProjection (fun i=>elimLiftRow c (M i))=
      (complexMatrixProjection M).comp (hypersurfaceFiberLine c) := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin (n+1), (elimLiftRow c (M i) j:ℂ)*x j)=
      ∑ j:Fin n,(M i j:ℂ)*(x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0)
  rw [Fin.sum_univ_succ]
  simp only [elimLiftRow,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_neg]
  push_cast
  simp only [mul_sub,Finset.sum_sub_distrib]
  have hh : (∑ j:Fin n, (M i j:ℂ)*(c j.succ:ℂ)/(c 0:ℂ))*x 0=
      ∑ j:Fin n, (M i j:ℂ)*((c j.succ:ℂ)/(c 0:ℂ)*x 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring
  rw [neg_mul,hh]; ring

theorem actual_normalization_step_lift {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) {F:CoordRing (n+1)} (hF:F∈MvPolynomial.vanishingIdeal ℂ V)
    (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0)
    (M:Fin d→RealCoords n)
    (hM:∃ g:CoordRing d→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ ((hypersurfaceFiberLine c) '' V)),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) :
    ∃ g:CoordRing d→ₐ[ℂ](CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ V),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (elimLiftRow c (M i))) := by
  let f:=linearElimStep (MvPolynomial.vanishingIdeal ℂ V) c (hc 0)
  have hf:f.IsIntegral:=linearElimStep_integral hF hc htop
  let J:=RingHom.ker f.toRingHom
  haveI:(MvPolynomial.vanishingIdeal ℂ V).IsPrime:=hV.2
  haveI : IsDomain (CoordRing (n+1) ⧸ MvPolynomial.vanishingIdeal ℂ V):=Ideal.Quotient.isDomain _
  haveI:J.IsPrime:=by
    unfold J
    rw [RingHom.ker_eq_comap_bot]
    haveI : (⊥:Ideal (CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ V)).IsPrime:=(by infer_instance)
    exact Ideal.comap_isPrime _ _
  have himage:(hypersurfaceFiberLine c) '' V=MvPolynomial.zeroLocus ℂ J := by
    rw [←elimRows_projection]
    exact integral_linear_image_eq_kernelZeroLocus hV.1 f _ (linearElimStep_rows V c (hc 0)) hf
  have hvI:MvPolynomial.vanishingIdeal ℂ ((hypersurfaceFiberLine c) '' V)=J := by
    rw [himage]
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
  rw [hvI] at hM
  obtain ⟨g,hgi,hgint,hg⟩:=hM
  let φ:=Ideal.kerLiftAlg f
  have hφcomp:φ.comp (Ideal.Quotient.mkₐ ℂ J)=f := by ext; rfl
  have hφint:φ.IsIntegral:=by
    have H:(φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral:=by rw [hφcomp];exact hf
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  refine ⟨φ.comp g,(Ideal.kerLiftAlg_injective f).comp hgi,hgint.trans g.toRingHom φ.toRingHom hφint,?_⟩
  intro i
  change φ (g (MvPolynomial.X i))=_
  have heq:=congrArg (fun q:CoordRing n⧸J=>φ q) (hg i)
  change φ (g (MvPolynomial.X i))=φ (Ideal.Quotient.mk J (realLinearForm (M i))) at heq
  rw [heq]
  change φ ((Ideal.Quotient.mkₐ ℂ J) (realLinearForm (M i)))=_
  have he:=congrArg (fun a:CoordRing n→ₐ[ℂ](CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ V)=>a (realLinearForm (M i))) hφcomp
  change φ ((Ideal.Quotient.mkₐ ℂ J) (realLinearForm (M i)))=f (realLinearForm (M i)) at he
  exact he.trans (linearElimStep_form _ c (hc 0) _)

/-- All components share the same actual finite real-linear projection,
while the additional closed sub-system is eliminated in the same coordinates. -/
theorem common_pure_normalization (n d m r D:ℕ) (hd:d≤n) (hr:0<r) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    :
    ∃ (M:Fin d→RealCoords n),
      (∀ j,∃ g:CoordRing d→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (W j)),
        Function.Injective g ∧ g.IsIntegral ∧ ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) ∧
      (∀ y, (systemZeros P∩(complexMatrixProjection M)⁻¹' {y}).Finite ∧
        (systemZeros P∩(complexMatrixProjection M)⁻¹' {y}).ncard≤D^(2^n-1)) ∧
      (∀ (m':ℕ) (Q:Fin m' → CoordRing n), (∀ i,(Q i).totalDegree≤D)→systemZeros Q⊆systemZeros P→
      ∃ (s:ℕ) (R:Fin s → CoordRing d),
        (complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
        ∀ i,(R i).totalDegree≤D^(2^n)) := by
  induction n generalizing d m r D with
  | zero =>
    have hdz:d=0:=by omega
    subst d
    let M:Fin 0→RealCoords 0:=fun i=>Fin.elim0 i
    have hM:complexMatrixProjection M=LinearMap.id:=by
      apply LinearMap.ext;intro x;funext i;exact Fin.elim0 i
    refine ⟨M,?_,?_,?_⟩
    · intro j
      have hj : W j=univ:=actual_full_dim_univ (hW.2 j).1.1 (hW.2 j).2
      refine ⟨Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),fun i=>Fin.elim0 i⟩
      exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by rw [hj,actual_vanishingIdeal_univ])).1
    · intro y
      rw [hM]
      have hs:systemZeros P∩(LinearMap.id:ComplexCoords 0→ₗ[ℂ]ComplexCoords 0)⁻¹' {y}⊆{y}:=by intro z hz; exact hz.2
      exact ⟨(finite_singleton y).subset hs,by simpa using ncard_le_ncard hs (finite_singleton y)⟩
    · intro m' Q hQ hQP
      refine ⟨m',Q,?_,?_⟩
      · rw [hM];exact Set.image_id _
      · intro i;simpa using hQ i
  | succ n ih =>
    by_cases hdn:d=n+1
    · subst d
      let M:Fin (n+1)→RealCoords (n+1):=fun i j=>if j=i then 1 else 0
      have hM:complexMatrixProjection M=LinearMap.id:=complexMatrixProjection_identity _
      refine ⟨M,?_,?_,?_⟩
      · intro j
        have hj : W j=univ:=actual_full_dim_univ (hW.2 j).1.1 (hW.2 j).2
        refine ⟨Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),?_⟩
        · exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by rw [hj,actual_vanishingIdeal_univ])).1
        · intro i
          rw [show realLinearForm (M i)=MvPolynomial.X i from realLinearForm_basis i]
          rfl
      · intro y
        rw [hM]
        have hs:systemZeros P∩(LinearMap.id:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (n+1))⁻¹' {y}⊆{y}:=by intro z hz; exact hz.2
        have hh : (systemZeros P∩(LinearMap.id:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (n+1))⁻¹' {y}).ncard≤1 := by simpa using ncard_le_ncard hs (finite_singleton y)
        exact ⟨(finite_singleton y).subset hs,hh.trans (Nat.one_le_pow _ _ (by omega))⟩
      · intro m' Q hQ hQP
        refine ⟨m',Q,?_,?_⟩
        · rw [hM];exact Set.image_id _
        · intro i
          exact (hQ i).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hD (Nat.one_le_pow _ _ (by decide:0<2)))
    · have hlt:d<n+1:=by omega
      obtain ⟨i,hi⟩:=pure_system_nonzero hW hlt
      have hj:=member_equation_positive_degree hW ⟨0,hr⟩ hi
      obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hi
      obtain ⟨s,P',hPP',hP',hPfiber⟩:=system_projection_direction D hP i hi hj c hc htop
      let W':Fin r→Set (ComplexCoords n):=fun j=>(hypersurfaceFiberLine c) '' W j
      have hW':PureSystemCover (d:=d) P' W':=projected_pure_cover hW i c hc htop hPP'
      obtain ⟨M,hM,hMfiber,hMQ⟩:=ih d s r (D^2) (by omega) hr (Nat.one_le_pow _ _ (by omega)) P' hP' W' hW'
      let N:Fin d→RealCoords (n+1):=fun j=>elimLiftRow c (M j)
      have hN:complexMatrixProjection N=(complexMatrixProjection M).comp (hypersurfaceFiberLine c):=complexMatrixProjection_lift c M
      refine ⟨N,?_,?_,?_⟩
      · intro j
        have hF:P i∈MvPolynomial.vanishingIdeal ℂ (W j):=by
          intro x hx
          have hx':x∈systemZeros P:=by rw [hW.1];exact mem_iUnion.mpr ⟨j,hx⟩
          exact hx' i
        exact actual_normalization_step_lift (hW.2 j).1 hF c hc htop M (hM j)
      · intro y
        let S:=systemZeros P'∩(complexMatrixProjection M)⁻¹' {y}
        let T:=systemZeros P∩(complexMatrixProjection N)⁻¹' {y}
        have hs:S.Finite:=(hMfiber y).1
        have hT:T=(⋃ z∈S,systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {z}):=by
          ext x
          change x∈systemZeros P ∧ complexMatrixProjection N x=y ↔_
          rw [hN]
          simp only [LinearMap.comp_apply,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
          constructor
          · rintro ⟨hx,hxy⟩
            refine ⟨_,⟨?_,hxy⟩,hx,rfl⟩
            rw [←hPP']; exact ⟨x,hx,rfl⟩
          · rintro ⟨z,hz,hx,rfl⟩
            exact ⟨hx,hz.2⟩
        have hTf:T.Finite:=by rw [hT]; exact hs.biUnion (fun z _=>(hPfiber z).1)
        have hIm:(hypersurfaceFiberLine c) '' T⊆S:=by
          rintro z ⟨x,hx,rfl⟩
          refine ⟨?_,?_⟩
          · rw [←hPP'];exact ⟨x,hx.1,rfl⟩
          · have H:=hx.2
            rw [hN] at H
            exact H
        have hbound:=ncard_le_mul_image_of_fibers T hTf (hypersurfaceFiberLine c) D (fun z=>
          (ncard_le_ncard (by intro x hx;exact ⟨hx.1.1,hx.2⟩) (hPfiber z).1).trans (hPfiber z).2)
        refine ⟨hTf,hbound.trans ?_⟩
        calc _≤S.ncard*D:=Nat.mul_le_mul_right _ (ncard_le_ncard hIm hs)
          _≤((D^2)^(2^n-1))*D:=Nat.mul_le_mul_right _ (hMfiber y).2
          _=D^(2^(n+1)-1):=by
            rw [←pow_mul,←pow_succ,show 2*(2^n-1)+1=2^(n+1)-1 by rw [pow_succ];have H:0<(2:ℕ)^n:=pow_pos (by decide) _;omega]
      · intro m' Q hQ hQP
        let Q0:Fin (m'+1) → CoordRing (n+1):=Fin.cons (P i) Q
        have hQ0:∀ j,(Q0 j).totalDegree≤D := by intro j;cases j using Fin.cases <;> simp [Q0,hP,hQ]
        have heQ:systemZeros Q0=systemZeros Q:=by
          ext x
          change (∀ j,MvPolynomial.eval x (Q0 j)=0)↔_
          rw [Fin.forall_fin_succ]
          simp only [Q0,Fin.cons_zero,Fin.cons_succ]
          exact ⟨fun h=>h.2,fun h=>⟨(hQP h) i,h⟩⟩
        obtain ⟨s',Q',hQQ',hQ',_⟩:=system_projection_direction D hQ0 0 hi hj c hc htop
        rw [heQ] at hQQ'
        have hQ'P':systemZeros Q'⊆systemZeros P':=by rw [←hQQ',←hPP'];exact image_mono hQP
        obtain ⟨t,R,hQR,hR⟩:=hMQ s' Q' hQ' hQ'P'
        refine ⟨t,R,?_,?_⟩
        · rw [hN]
          change (complexMatrixProjection M ∘ hypersurfaceFiberLine c) '' systemZeros Q=systemZeros R
          calc _ = (complexMatrixProjection M) '' ((hypersurfaceFiberLine c) '' systemZeros Q) := (Set.image_image _ _ _).symm
            _ = _ := by rw [hQQ',hQR]
        · intro i
          have hh:=hR i
          rw [←pow_mul] at hh
          simpa only [pow_succ,mul_comm] using hh

end
end R163.Actual

end

/-! ## R163.ActualWallBudgetCoarse -/

@[expose] public section

namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem linearComponentPoly_degree {n d:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords d) (i:Fin d):
    (linearComponentPoly L i).totalDegree≤1 := by
  unfold linearComponentPoly
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem equations_finite_section_degree {n m d D:ℕ} (P:Fin m → CoordRing n)
    (hD:1≤D) (hP:∀ i,(P i).totalDegree≤D) : AffineDegreeLE (systemZeros P) d (D^(2^n-1)) := by
  intro L y hfin
  let Q:Fin (m+d) → CoordRing n:=Fin.addCases P (fun i=>linearComponentPoly L i-MvPolynomial.C (y i))
  have hQ:∀ i,(Q i).totalDegree≤D := by
    intro i
    refine Fin.addCases (fun j=>by simpa [Q] using hP j) (fun j=>?_) i
    simp only [Q,Fin.addCases_right]
    exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)];exact (linearComponentPoly_degree L j).trans hD)
  have hT:systemZeros Q=systemZeros P∩L⁻¹' {y}:=by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔_
    constructor
    · intro h
      refine ⟨fun i=>?_,?_⟩
      · simpa [Q] using h (Fin.castAdd d i)
      · funext i
        simpa only [Q,Fin.addCases_right,map_sub,MvPolynomial.eval_C,linearComponentPoly_eval,sub_eq_zero] using h (Fin.natAdd m i)
    · intro h i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simpa [Q] using h.1 j
      · simpa only [Q,Fin.addCases_right,map_sub,MvPolynomial.eval_C,linearComponentPoly_eval,sub_eq_zero] using congrFun h.2 j
  rw [←hT]
  exact actual_finite_system_bound n _ D hD Q hQ (hT.symm ▸ hfin)

theorem pure_system_component_count {n d m r D:ℕ} (hd:d≤n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (hsep:∀ i j,i≠j→¬W i⊆W j) : r≤D^(2^n-1) := by
  classical
  by_cases hr:0<r
  · obtain ⟨M,hM,hfiber,_⟩:=common_pure_normalization n d m r D hd hr hD P hP W hW
    let L:=complexMatrixProjection M
    have honto:∀ j,L '' W j=univ:=by
      intro j
      obtain ⟨g,hgi,hgint,hg⟩:=hM j
      exact linearNormalization_surjective (hW.2 j).1.1 g M hg hgint hgi
    have havoid: ∀ p:Fin r×Fin r,∃ F:CoordRing d,F≠0 ∧
        (p.1≠p.2→∀ x∈W p.1∩W p.2,MvPolynomial.eval (L x) F=0) := by
      intro p
      by_cases h:p.1=p.2
      · exact ⟨1,one_ne_zero,fun h'=>False.elim (h' h)⟩
      · have hAlg:=inter_algebraic (hW.2 p.1).1.1 (hW.2 p.2).1.1
        have hlt:=proper_dimension_drop (hW.2 p.1).1 hAlg ⟨inter_subset_left,fun hsub=>hsep _ _ h (hsub.trans inter_subset_right)⟩
        rw [(hW.2 p.1).2] at hlt
        obtain ⟨F,hF,hFa⟩:=actual_image_polynomial_of_dim_lt hAlg (dim_lt_nat_of_add_one_le hlt) L
        exact ⟨F,hF,fun _=>hFa⟩
    choose F hF hFa using havoid
    let G:=∏ p:Fin r×Fin r,F p
    have hG:G≠0:=Finset.prod_ne_zero_iff.mpr (fun p _=>hF p)
    have hz:∃ y:RealCoords d,MvPolynomial.eval (realEmbed y) G≠0 := by
      by_contra! hn
      exact hG (complexPoly_eq_zero_of_real_eval _ hn)
    obtain ⟨y,hy⟩:=hz
    have hchoose:∀ j,∃ x∈W j,L x=realEmbed y:=by
      intro j
      have hx:realEmbed y∈L '' W j:=by rw [honto];exact mem_univ _
      exact hx
    choose x hx hxy using hchoose
    have hinj:Function.Injective x:=by
      intro i j heq
      by_contra hn
      have hh:=hFa (i,j) hn (x i) ⟨hx i,heq.symm ▸ hx j⟩
      rw [hxy] at hh
      apply hy
      unfold G
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) hh
    let T:=systemZeros P∩L⁻¹' {realEmbed y}
    have hTF:T.Finite:=(hfiber (realEmbed y)).1
    have hxs:∀ j,x j∈T := by
      intro j
      refine ⟨?_,hxy j⟩
      rw [hW.1]
      exact mem_iUnion.mpr ⟨j,hx j⟩
    have HH: (Finset.univ.image x : Finset (ComplexCoords n))⊆hTF.toFinset:=by
      intro z hz
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hz
      exact hTF.mem_toFinset.mpr (hxs j)
    have hh:=Finset.card_le_card HH
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,←Set.ncard_eq_toFinset_card _ hTF] at hh
    exact hh.trans (hfiber (realEmbed y)).2
  · have he:r=0:=by omega
    rw [he]
    exact Nat.zero_le _

theorem pure_system_total_degree {n d m r D:ℕ} (hd:d<n) (hD:1≤D)
    (P:Fin m → CoordRing n) (hP:∀ i,(P i).totalDegree≤D)
    (W:Fin r→Set (ComplexCoords n)) (hW:PureSystemCover (d:=d) P W)
    (hsep:∀ i j,i≠j→¬W i⊆W j) : VarietyBudget d (D^(4^n-1)) (systemZeros P) := by
  let b:=D^((2^n)*(2^n-1))
  have hb:1≤b:=Nat.one_le_pow _ _ (by omega)
  refine ⟨r,W,fun _=>d,fun _=>b,hW.1,?_,?_⟩
  · intro j
    refine ⟨le_rfl,(hW.2 j).1,(hW.2 j).2,hb,?_⟩
    obtain ⟨s,Q,hQ,hQdeg⟩:=pure_component_equations n d m r D hd hD P hP W hW j
    rw [hQ,show b=(D^(2^n))^(2^n-1) by dsimp [b]; rw [←pow_mul]]
    exact equations_finite_section_degree Q (Nat.one_le_pow _ _ (by omega)) hQdeg
  · have hcount:=pure_system_component_count hd.le hD P hP W hW hsep
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc r*b≤D^(2^n-1)*b:=Nat.mul_le_mul_right _ hcount
      _=D^(4^n-1):=by
        dsimp [b]
        rw [←pow_add]
        congr 1
        have h:0<(2:ℕ)^n:=pow_pos (by decide) _
        rw [show 4^n=(2:ℕ)^n*2^n by rw [←mul_pow];norm_num]
        rw [Nat.mul_sub_left_distrib, mul_one]
        have hle : (2:ℕ)^n≤2^n*2^n := by simpa using Nat.mul_le_mul_left (2^n) (show 1≤2^n from by omega)
        omega

theorem actual_wall_coarse_budget {n k B D:ℕ} {V:Set (ComplexCoords n)}
    (hV:IrredBudget (k+1) B V) (hk:k<n) (hBD:B≤D)
    (g:CoordRing (k+1)→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M:Fin (k+1)→RealCoords n)
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) (hqD:q.totalDegree≤D) :
    VarietyBudget k (B*D^(4^n-1)) (actualWall V (complexMatrixProjection M) q) := by
  obtain ⟨s,P,hP,hPd⟩:=actual_lowDegreeEquationBridge n _ _ V hV
  let F:=realLinearPullback M (MvPolynomial.map Complex.ofRealHom q)
  let Q:Fin (s+1) → CoordRing n:=Fin.cons F P
  have hQ:∀ i,(Q i).totalDegree≤D := by
    intro i
    cases i using Fin.cases
    · exact (realLinearPullback_degree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hqD)
    · exact (hPd _).trans hBD
  have hT:systemZeros Q=actualWall V (complexMatrixProjection M) q := by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔(x∈V ∧ MvPolynomial.eval (complexMatrixProjection M x) (MvPolynomial.map Complex.ofRealHom q)=0)
    rw [Fin.forall_fin_succ,hP]
    simp only [Q,Fin.cons_zero,Fin.cons_succ]
    unfold F
    rw [realLinearPullback_eval,and_comm]
    rfl
  obtain ⟨r,W,hW,hWI⟩:=actual_wall_pure_cover hV.1 g M hgi hgin hg q hq
  have hc:PureSystemCover (d:=k) Q W:=⟨hT.trans hW,fun i=>⟨(hWI i).1,(hWI i).2.1⟩⟩
  have hbudget:=pure_system_total_degree hk (hV.2.2.1.trans hBD) Q hQ W hc (fun i j h=> (hWI i).2.2 j h)
  rw [hT] at hbudget
  obtain ⟨r,part,d,b,hW,hpart,hsum⟩:=hbudget
  exact ⟨r,part,d,b,hW,hpart,hsum.trans (by simpa using Nat.mul_le_mul_right (D^(4^n-1)) hV.2.2.1)⟩

end
end R163.Actual

end
