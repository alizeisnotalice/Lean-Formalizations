module
public import R529.RootCountAlgebra
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
namespace R529
open Finset Set Filter MvPolynomial
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 500000

variable {n:ℕ}

def polynomialSystem (Q:Fin n→Poly n)(x:Fin n→ℝ):Fin n→ℝ:=fun i=>MvPolynomial.eval x (Q i)

lemma polynomial_eval_smooth (p:Poly n):
    ContDiff ℝ ⊤ (fun x:Fin n→ℝ=>MvPolynomial.eval x p):=by
  simp_rw [MvPolynomial.eval_eq']
  apply ContDiff.sum
  intro s hs
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro j hj
  exact (contDiff_apply ℝ (fun _:Fin n=>ℝ) j).pow _

lemma polynomialSystem_smooth (Q:Fin n→Poly n):ContDiff ℝ ⊤ (polynomialSystem Q):=by
  apply contDiff_pi.mpr
  intro i
  exact polynomial_eval_smooth (Q i)

def perturbedSystem (Q:Fin n→Poly n)(D:Fin n→ℕ)(p:ℝ×(Fin n→ℝ)):Fin n→ℝ:=
  polynomialSystem Q p.2+p.1•(fun i=>p.2 i^(D i+1))

lemma perturbedSystem_smooth (Q:Fin n→Poly n)(D:Fin n→ℕ):ContDiff ℝ ⊤ (perturbedSystem Q D):=by
  apply ContDiff.add ((polynomialSystem_smooth Q).comp contDiff_snd)
  apply contDiff_fst.smul
  apply contDiff_pi.mpr
  intro i
  have h:ContDiff ℝ ⊤ (fun x:Fin n→ℝ=>x i):=contDiff_apply ℝ (fun _:Fin n=>ℝ) i
  change ContDiff ℝ ⊤ (((fun x:Fin n→ℝ=>x i) ∘ Prod.snd : ℝ×(Fin n→ℝ)→ℝ)^ (D i+1))
  exact (h.comp contDiff_snd).pow _

lemma perturbedSystem_partial (Q:Fin n→Poly n)(D:Fin n→ℕ)(x:Fin n→ℝ):
    fderiv ℝ (perturbedSystem Q D) (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n→ℝ)=
      fderiv ℝ (polynomialSystem Q) x:=by
  have hF:=((perturbedSystem_smooth Q D).differentiable (by norm_num)).differentiableAt.hasFDerivAt (x:=((0:ℝ),x))
  have hG:HasFDerivAt (fun x:Fin n→ℝ=>((0:ℝ),x)) (ContinuousLinearMap.inr ℝ ℝ (Fin n→ℝ)) x:=
    (ContinuousLinearMap.inr ℝ ℝ (Fin n→ℝ)).hasFDerivAt
  have H:=hF.comp x hG
  have he:(perturbedSystem Q D ∘ fun x:Fin n→ℝ=>((0:ℝ),x))=polynomialSystem Q:=by
    funext x
    simp [Function.comp_def,perturbedSystem]
  rw [he] at H
  exact H.fderiv.symm

lemma perturbed_root_near (Q:Fin n→Poly n)(D:Fin n→ℕ)(x:Fin n→ℝ)
    (hx:polynomialSystem Q x=0)(hi:(fderiv ℝ (polynomialSystem Q) x).IsInvertible):
    ∃φ:ℝ→Fin n→ℝ,Tendsto φ (𝓝 0) (𝓝 x) ∧
      (∀ᶠε in 𝓝 (0:ℝ),perturbedSystem Q D (ε,φ ε)=0):=by
  have hd:HasStrictFDerivAt (perturbedSystem Q D) (fderiv ℝ (perturbedSystem Q D) (0,x)) (0,x):=
    (perturbedSystem_smooth Q D).hasStrictFDerivAt (by norm_num)
  have hp:(fderiv ℝ (perturbedSystem Q D) (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n→ℝ)).IsInvertible:=by
    rw [perturbedSystem_partial]
    exact hi
  refine ⟨hd.implicitFunctionOfProdDomain hp,hd.tendsto_implicitFunctionOfProdDomain hp,?_⟩
  filter_upwards [hd.eventually_apply_implicitFunctionOfProdDomain hp] with ε hε
  exact hε.trans (by simp [perturbedSystem,hx])

/-- Actual degree bound for the invertible real common zeros, not a
Bezout hypothesis. Perturbation is justified by the implicit function theorem;
the finite algebraic estimate is proved by decreasing total degree and
evaluation interpolation. -/
theorem actual_nondegenerate_root_count {ι:Type*}[Fintype ι][DecidableEq ι]
    (Q:Fin n→Poly n)(D:Fin n→ℕ)(hD:∀i,(Q i).totalDegree≤D i)
    (z:ι→Fin n→ℝ)(hinj:Function.Injective z)
    (hz:∀t,polynomialSystem Q (z t)=0)(hreg:∀t,(fderiv ℝ (polynomialSystem Q) (z t)).IsInvertible):
    Fintype.card ι≤∏i,(D i+1):=by
  choose φ hφ hroot using fun t=>perturbed_root_near Q D (z t) (hz t) (hreg t)
  have hroots:∀ᶠε in 𝓝 (0:ℝ),∀t,perturbedSystem Q D (ε,φ t ε)=0:=
    Filter.eventually_all.mpr hroot
  have hsep(a b:ι):∀ᶠε in 𝓝 (0:ℝ),a≠b→φ a ε≠φ b ε:=by
    by_cases hab:a=b
    · exact Eventually.of_forall fun ε h=>False.elim (h hab)
    · have hh: Tendsto (fun ε=>φ a ε-φ b ε) (𝓝 0) (𝓝 (z a-z b)):=(hφ a).sub (hφ b)
      have hne:z a-z b≠0:=sub_ne_zero.mpr (fun h=>hab (hinj h))
      filter_upwards [hh.eventually_ne hne] with ε hε _
      exact sub_ne_zero.mp hε
  have hseps:∀ᶠε in 𝓝 (0:ℝ),∀a b:ι,a≠b→φ a ε≠φ b ε:=
    Filter.eventually_all.mpr (fun a=>Filter.eventually_all.mpr (hsep a))
  have he:∀ᶠε in 𝓝[≠] (0:ℝ),ε≠0 ∧ (∀t,perturbedSystem Q D (ε,φ t ε)=0) ∧
      (∀a b:ι,a≠b→φ a ε≠φ b ε):=by
    filter_upwards [self_mem_nhdsWithin,
      hroots.filter_mono nhdsWithin_le_nhds,hseps.filter_mono nhdsWithin_le_nhds] with ε hε h1 h2
    exact ⟨by simpa using hε,h1,h2⟩
  obtain ⟨ε,hnz,h1,h2⟩:=he.exists
  apply actual_perturbed_root_count (fun t=>φ t ε) (fun a b h=>by by_contra hn;exact h2 a b hn h) D Q hD ε hnz
  intro t i
  have H:=congrFun (h1 t) i
  exact H

end
end R529
