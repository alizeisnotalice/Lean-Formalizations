module
public import R533.ActualContactSpecialization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section
namespace R533.Actual
open Polynomial MvPolynomial Finset Set
open scoped BigOperators
noncomputable section

variable {F K:Type*}[Field F][Field K][Algebra F K][IsAlgClosed K]

/-- Actual finite residue extension containing a root of q embeds into any
algebraic closure containing a specified root of q. This fixes the required
root, not merely some conjugate. -/
theorem contact_residue_root_embedding {Q:Type*}[Field Q][Algebra F Q][FiniteDimensional F Q]
    (q:F[X])(hq:Irreducible q)(t0:Q)(t:K)
    (h0:Polynomial.aeval t0 q=0)(ht:Polynomial.aeval t q=0):
    ∃φ:Q→ₐ[F]K,φ t0=t:=by
  letI:Fact (Irreducible q):=⟨hq⟩
  let B:=AdjoinRoot q
  letI:Field B:=inferInstanceAs (Field (AdjoinRoot q))
  have h0':q.eval₂ (algebraMap F Q) t0=0:=h0
  have ht':q.eval₂ (algebraMap F K) t=0:=ht
  let ψQ:B→ₐ[F]Q:=AdjoinRoot.liftAlgHom q (Algebra.ofId F Q) t0 h0'
  let ψK:B→ₐ[F]K:=AdjoinRoot.liftAlgHom q (Algebra.ofId F K) t ht'
  letI:Algebra B Q:=ψQ.toRingHom.toAlgebra
  letI:Algebra B K:=ψK.toRingHom.toAlgebra
  haveI:IsScalarTower F B Q:=IsScalarTower.of_algebraMap_eq fun a=>(ψQ.commutes a).symm
  haveI:IsScalarTower F B K:=IsScalarTower.of_algebraMap_eq fun a=>(ψK.commutes a).symm
  haveI:Algebra.IsAlgebraic B Q:=Algebra.IsAlgebraic.tower_top (K:=F) B
  let φ:Q→ₐ[B]K:=IsAlgClosed.lift
  refine ⟨φ.restrictScalars F,?_⟩
  change φ t0=t
  have hQ:algebraMap B Q (AdjoinRoot.root q)=t0:=AdjoinRoot.lift_root h0'
  have hK:algebraMap B K (AdjoinRoot.root q)=t:=AdjoinRoot.lift_root ht'
  rw[←hQ,φ.commutes,hK]

/-- Specializing the actual coefficient polynomial at a given algebraic
root is equivalent to the corresponding maximal-residue construction. -/
theorem contact_actual_specialized_point {σ:Type*}[Finite σ]
    (S:Set (MvPolynomial σ F[X]))(q:F[X])(hq:Irreducible q)(t:K)
    (ht:Polynomial.aeval t q=0)
    (hProper:Ideal.span S⊔Ideal.span {MvPolynomial.C (σ:=σ) q}≠⊤):
    ∃x:σ→K,∀p∈S,MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap F K) t) x p=0:=by
  let J:=Ideal.span S⊔Ideal.span {MvPolynomial.C (σ:=σ) q}
  obtain ⟨M,hM,hMJ⟩:=Ideal.exists_le_maximal J hProper
  letI:M.IsMaximal:=hM
  let Q:Type _:=MvPolynomial σ F[X]⧸M
  letI:Field Q:=Ideal.Quotient.field M
  letI:FiniteDimensional F Q:=finite_of_finite_type_of_isJacobsonRing _ _
  let ψ:MvPolynomial σ F[X]→+*Q:=Ideal.Quotient.mk M
  let ρ:F[X]→+*Q:=ψ.comp MvPolynomial.C
  let t0:=ρ Polynomial.X
  have hρC:ρ.comp Polynomial.C=algebraMap F Q:=by
    ext a
    rfl
  have hρ:ρ=Polynomial.eval₂RingHom (algebraMap F Q) t0:=by
    apply Polynomial.ringHom_ext
    · intro a
      have H:=congrArg (fun f:F→+*Q=>f a) hρC
      simpa using H
    · simp[t0]
  have hMq:ρ q=0:=Ideal.Quotient.eq_zero_iff_mem.2 (hMJ (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
  have h0:Polynomial.aeval t0 q=0:=by
    rw[hρ] at hMq
    exact hMq
  obtain ⟨φ,hφ⟩:=contact_residue_root_embedding q hq t0 t h0 ht
  let e:MvPolynomial σ F[X]→+*K:=φ.toRingHom.comp ψ
  let v:σ→K:=fun j=>e (MvPolynomial.X j)
  have heρ:e.comp MvPolynomial.C=Polynomial.eval₂RingHom (algebraMap F K) t:=by
    apply Polynomial.ringHom_ext
    · intro a
      change φ (ρ (Polynomial.C a))=_
      have H:=congrArg (fun f:F→+*Q=>f a) hρC
      rw[show ρ (Polynomial.C a)=algebraMap F Q a from H,φ.commutes]
      simp
    · change φ t0=_
      simpa using hφ
  have he:e=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap F K) t) v:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      have H:=congrArg (fun f:F[X]→+*K=>f a) heρ
      simpa using H
    · intro j
      simp[v]
  refine ⟨v,fun p hp=>?_⟩
  rw[←he]
  have hpM:p∈M:=hMJ (Ideal.mem_sup_left (Ideal.subset_span hp))
  change φ (Ideal.Quotient.mk M p)=0
  rw[Ideal.Quotient.eq_zero_iff_mem.2 hpM,map_zero]

end
end R533.Actual
