module
public import R604.ActualCADComplexProjectionConstancy
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Sequences

@[expose] public section
namespace R604
open Polynomial Filter Set
open scoped Classical Topology
noncomputable section

def ComplexRootRoster {d:ℕ} (p:ℂ[X])(u:Fin d→ℂ):Prop :=
  p = Polynomial.C p.leadingCoeff * ∏ i, (Polynomial.X-Polynomial.C (u i))

theorem complexRootRoster_exists (p:ℂ[X]) (d:ℕ)(hD:p.natDegree=d) :
    ∃u:Fin d→ℂ,ComplexRootRoster p u:=by
  let l:=p.roots.toList
  have hL:l.length=d:=by
    rw [Multiset.length_toList,←(IsAlgClosed.splits p).natDegree_eq_card_roots,hD]
  let u:Fin d→ℂ:=fun i=>l.get (Fin.cast hL.symm i)
  have hl:List.ofFn u=l:=by
    apply List.ext_get
    · simp [hL]
    · intro n hn hn'
      simp [u,List.get_ofFn]
  refine ⟨u,?_⟩
  unfold ComplexRootRoster
  have hp: p=Polynomial.C p.leadingCoeff*(p.roots.map (fun z=>Polynomial.X-Polynomial.C z)).prod:=
    (IsAlgClosed.splits p).eq_prod_roots
  rw [←Multiset.coe_toList p.roots] at hp
  change p=Polynomial.C p.leadingCoeff*((l:Multiset ℂ).map (fun z=>Polynomial.X-Polynomial.C z)).prod at hp
  rw [←hl] at hp
  simpa [List.prod_ofFn] using hp

theorem complexRootRoster_isRoot {d:ℕ}{p:ℂ[X]}{u:Fin d→ℂ}
    (h:ComplexRootRoster p u)(i:Fin d):p.IsRoot (u i):=by
  unfold ComplexRootRoster at h
  rw [Polynomial.IsRoot.def,h,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simp

theorem complexRootRoster_roots {d:ℕ}{p:ℂ[X]}{u:Fin d→ℂ}
    (h:ComplexRootRoster p u)(hp:p≠0):
    p.roots=Multiset.map u Finset.univ.val:=by
  unfold ComplexRootRoster at h
  rw [h,Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hp),
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _=>Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]
  simp

/-- Coefficient convergence at fixed degree implies evaluation convergence,
including evaluation at arbitrary fixed complex points. -/
theorem complex_eval_tendsto_of_coeff {d:ℕ}(p:ℂ[X])(P:ℕ→ℂ[X])
    (hd:p.natDegree=d)(hD:∀n,(P n).natDegree=d)
    (hc:∀k,Tendsto (fun n=>(P n).coeff k) atTop (𝓝 (p.coeff k)))(z:ℂ):
    Tendsto (fun n=>(P n).eval z) atTop (𝓝 (p.eval z)):=by
  have h1:∀n,(P n).eval z=∑k∈Finset.range (d+1),(P n).coeff k*z^k:=by
    intro n
    rw [Polynomial.eval_eq_sum_range,hD]
  have h2:p.eval z=∑k∈Finset.range (d+1),p.coeff k*z^k:=by
    rw [Polynomial.eval_eq_sum_range,hd]
  simp_rw [h1,h2]
  exact tendsto_finsetSum _ fun k _=>(hc k).mul tendsto_const_nhds

/-- The limit of any convergent subsequence of actual root vectors
is an actual root vector of the limiting polynomial, with multiplicity. -/
theorem complexRootRoster_limit {d:ℕ}(p:ℂ[X])(P:ℕ→ℂ[X])
    (hd:p.natDegree=d)(hD:∀n,(P n).natDegree=d)
    (hc:∀k,Tendsto (fun n=>(P n).coeff k) atTop (𝓝 (p.coeff k)))
    (u:ℕ→Fin d→ℂ)(hu:∀n,ComplexRootRoster (P n) (u n))
    (v:Fin d→ℂ)(hv:Tendsto u atTop (𝓝 v)):
    ComplexRootRoster p v:=by
  unfold ComplexRootRoster
  apply Polynomial.funext
  intro z
  have hA:=complex_eval_tendsto_of_coeff p P hd hD hc z
  have hB:Tendsto (fun n=>(P n).leadingCoeff * ∏i,(z-u n i)) atTop
    (𝓝 (p.leadingCoeff*∏i,(z-v i))):=by
    apply Tendsto.mul
    · simpa only [←Polynomial.coeff_natDegree,hD,hd] using hc d
    · apply tendsto_finsetProd
      intro i _
      exact tendsto_const_nhds.sub (tendsto_pi_nhds.mp hv i)
  have he:∀n,(P n).eval z=(P n).leadingCoeff * ∏ i,(z-u n i):=by
    intro n
    have hn:=hu n
    unfold ComplexRootRoster at hn
    conv_lhs=>rw [hn]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X]
  exact tendsto_nhds_unique hA (by simpa only [←he] using hB)

end
end R604
