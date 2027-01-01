module
public import R604.ActualMixedRegularRootCount

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_regular_roots_finite_subset_bound {n:ℕ}
    (P:Fin n→MvPolynomial (Fin n) ℝ)(d:Fin n→ℕ)(hD:∀i,(P i).totalDegree≤d i)
    (T:Set (actualRegularPolynomialRoots P))[Fintype T]:
    Fintype.card T≤∏i:Fin n,(d i+1):=by
  let K:Fin n→ℕ:=fun i=>d i+1
  have hPert:∀x:T,∃g:ℝ→Ambient n,g 0=x.val.val∧ContinuousAt g 0∧
      ∀ᶠδ in 𝓝 (0:ℝ),∀i,saEval (P i) (g δ)+δ*(g δ i)^(K i)=0:=
    fun x=>actual_regular_polynomial_root_perturbation P K x.val.val x.val.property
  choose g hG hCont hE using hPert
  have hPair:∀x y:T,∀ᶠδ in 𝓝 (0:ℝ),(x≠y→g x δ≠g y δ):=by
    intro x y
    by_cases hxy:x=y
    · filter_upwards with δ; simp [hxy]
    · have hne:g x 0≠g y 0:=by
        intro H
        apply hxy
        apply Subtype.ext
        apply Subtype.ext
        exact (hG x).symm.trans (H.trans (hG y))
      have hPairCont:ContinuousAt (fun δ:ℝ=>(g x δ,g y δ)) 0:=(hCont x).prodMk (hCont y)
      have hO:IsOpen {w:Ambient n×Ambient n|w.1≠w.2}:=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl
      have H:∀ᶠδ in 𝓝 (0:ℝ),g x δ≠g y δ:=
        hPairCont.tendsto.eventually (hO.mem_nhds hne)
      exact H.mono (fun δ h=>fun _=>h)
  have hPairAll:∀ᶠδ in 𝓝 (0:ℝ),∀x y:T,x≠y→g x δ≠g y δ:=
    Filter.eventually_all.mpr (fun x=>Filter.eventually_all.mpr (hPair x))
  have hAll:∀ᶠδ in 𝓝 (0:ℝ),(∀x:T,∀i,saEval (P i) (g x δ)+δ*(g x δ i)^(K i)=0)∧
    (∀x y:T,x≠y→g x δ≠g y δ):=(Filter.eventually_all.mpr hE).and hPairAll
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hAll
  let δ:=ε/2
  have hδ:δ≠0:=by unfold δ;positivity
  have hd:δ∈Metric.ball (0:ℝ) ε:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by unfold δ;positivity)]
    unfold δ
    linarith
  have hOK:=hball hd
  let G:Fin n→MvPolynomial (Fin n) ℝ:=fun i=>MvPolynomial.C (-δ⁻¹)*P i
  have hGdeg:∀i,(G i).totalDegree<K i:=by
    intro i
    have H:=(MvPolynomial.totalDegree_mul (MvPolynomial.C (-δ⁻¹):MvPolynomial (Fin n) ℝ) (P i))
    rw [MvPolynomial.totalDegree_C,zero_add] at H
    exact (H.trans (hD i)).trans_lt (Nat.lt_succ_self (d i))
  let S: Set (Ambient n):={x|∀i,x i^(K i)=saEval (G i) x}
  have hS:∀x:T,g x δ∈S:=by
    intro x i
    have H:=hOK.1 x i
    change (g x δ i)^(K i)=saEval (G i) (g x δ)
    unfold G saEval
    rw [map_mul,MvPolynomial.eval_C]
    change (MvPolynomial.eval (fun j=>(g x δ) j) (P i))+δ*(g x δ i)^(K i)=0 at H
    field_simp
    linarith
  let f:T→S:=fun x=>⟨g x δ,hS x⟩
  have hf:Function.Injective f:=by
    intro x y h
    by_contra hne
    exact hOK.2 x y hne (congrArg (fun z:S=>z.val) h)
  have H:=actualMixedPurePower_solution_count (K:=K) (fun i=>Nat.succ_pos _) G hGdeg
  haveI:Finite S:=H.1
  have Hc:Nat.card T≤∏i:Fin n,K i:=(Nat.card_le_card_of_injective f hf).trans H.2
  rw [Nat.card_eq_fintype_card] at Hc
  exact Hc

/-- A genuine mixed-degree regular real root bound, without a classical
Bézout premise: perturb by pure powers of individual row degrees+1,
preserve every finite roster of nonsingular actual roots by the analytic
inverse theorem, and use mixed monomial-box reduction. -/
theorem actual_mixed_regular_polynomial_roots {n:ℕ}
    (P:Fin n→MvPolynomial (Fin n) ℝ)(d:Fin n→ℕ)(hD:∀i,(P i).totalDegree≤d i):
    Finite (actualRegularPolynomialRoots P)∧
      Nat.card (actualRegularPolynomialRoots P)≤∏i:Fin n,(d i+1):=by
  classical
  let S:=actualRegularPolynomialRoots P
  let B:=∏i:Fin n,(d i+1)
  have hFin:(Set.univ:Set S).Finite:=by
    by_contra h
    have hInf:(Set.univ:Set S).Infinite:=h
    obtain ⟨T,_,hT,hC⟩:=hInf.exists_subset_ncard_eq (B+1)
    letI:Fintype T:=hT.fintype
    have H:=actual_regular_roots_finite_subset_bound P d hD T
    rw [←Nat.card_eq_fintype_card] at H
    change T.ncard≤B at H
    omega
  haveI:Finite (Set.univ:Set S):=hFin.to_subtype
  haveI:Finite S:=Finite.of_injective (fun x:S=>(⟨x,Set.mem_univ x⟩:(Set.univ:Set S)))
    (fun _ _ h=>congrArg Subtype.val h)
  letI:Fintype S:=Fintype.ofFinite S
  letI:Fintype (Set.univ:Set S):=hFin.fintype
  have H:=actual_regular_roots_finite_subset_bound P d hD (Set.univ:Set S)
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.Set.univ S)).symm.le.trans H

end
end R604
