module
public import R604.ActualPurePowerCriticalCount

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualMixedBoxExponent {n:ℕ}{K:Fin n→ℕ}(u:(i:Fin n)→Fin (K i)):Fin n→₀ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>(u i).val)

def actualMixedBoxMonomialEval {n:ℕ}{K:Fin n→ℕ}(S:Set (Ambient n))(u:(i:Fin n)→Fin (K i)):S→ℝ:=
  actualEvalOnSet S (MvPolynomial.monomial (actualMixedBoxExponent u) 1)

theorem actualMixedPurePower_eval_span {n:ℕ}{K:Fin n→ℕ}(hK:∀i,0<K i)(S:Set (Ambient n))
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K i)
    (hS:∀x∈S,∀i,x i^(K i)=saEval (g i) x):
    ∀p:MvPolynomial (Fin n) ℝ,actualEvalOnSet S p∈
       Submodule.span ℝ (Set.range (actualMixedBoxMonomialEval (K:=K) S)):=by
  let V:=Submodule.span ℝ (Set.range (actualMixedBoxMonomialEval (K:=K) S))
  let M:=actualEvalOnSet S
  have H:∀d:ℕ,∀u:Fin n→₀ℕ,u.sum (fun _ j=>j)=d→
      ∀c:ℝ,M (MvPolynomial.monomial u c)∈V:=by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih=>
      intro u hu c
      by_cases h:∀i,u i<K i
      · let v:(i:Fin n)→Fin (K i):=fun i=>⟨u i,h i⟩
        have hv:actualMixedBoxExponent v=u:=by ext i;rfl
        have H1:M (MvPolynomial.monomial u 1)∈V:=by
          change _∈Submodule.span ℝ (Set.range (actualMixedBoxMonomialEval (K:=K) S))
          exact Submodule.subset_span ⟨v,by unfold actualMixedBoxMonomialEval;rw [hv]⟩
        have H2:=V.smul_mem c H1
        rw [←map_smul] at H2
        simpa [MvPolynomial.smul_monomial] using H2
      · push_neg at h
        obtain ⟨i,hi⟩:=h
        let w:=u-Finsupp.single i (K i)
        have hLE:Finsupp.single i (K i)≤u:=by
          intro j;by_cases hj:j=i
          · subst j;simpa using hi
          · simp [Finsupp.single_eq_of_ne hj]
        have hEq:w+Finsupp.single i (K i)=u:=tsub_add_cancel_of_le hLE
        have hWeight:w.sum (fun _ j=>j)+K i=d:=by
          have HH:=congrArg (fun z:Fin n→₀ℕ=>z.sum (fun _ j=>j)) hEq
          rw [actualExponentWeight_add,Finsupp.sum_single_index (by rfl),hu] at HH
          exact HH
        have hEval:M (MvPolynomial.monomial u c)=M (MvPolynomial.monomial w c*g i):=by
          funext x
          change saEval _ x.val=saEval _ x.val
          rw [←hEq,MvPolynomial.monomial_add_single]
          change MvPolynomial.eval _ _=MvPolynomial.eval _ _
          rw [map_mul,map_pow,MvPolynomial.eval_X,map_mul,hS x.val x.property i]
          rfl
        rw [hEval]
        have hExpand: M (MvPolynomial.monomial w c*g i)=M (MvPolynomial.monomial w c*
            ∑v∈(g i).support,MvPolynomial.monomial v ((g i).coeff v)):=
          congrArg (fun p=>M (MvPolynomial.monomial w c*p)) (g i).as_sum
        rw [hExpand,Finset.mul_sum,map_sum]
        apply Submodule.sum_mem
        intro v hv
        rw [MvPolynomial.monomial_mul_monomial]
        have hV:=MvPolynomial.le_totalDegree hv
        have hlt:(w+v).sum (fun _ j=>j)<d:=by
          rw [actualExponentWeight_add]
          have hh:=hg i
          omega
        exact ih _ hlt (w+v) rfl _
  intro p
  rw [p.as_sum,map_sum]
  exact Submodule.sum_mem _ (fun u hu=>H _ u rfl _)

theorem actualMixedPurePower_finite_subset_bound {n:ℕ}{K:Fin n→ℕ}(hK:∀i,0<K i)(T:Set (Ambient n))[Fintype T]
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K i)
    (hS:∀x∈T,∀i,x i^(K i)=saEval (g i) x):
    Fintype.card T≤(∏i:Fin n,K i):=by
  have H:Submodule.span ℝ (Set.range (actualMixedBoxMonomialEval (K:=K) T))=⊤:=by
    apply top_unique
    intro y hy
    obtain ⟨p,rfl⟩:=actualEvalOnFinite_surjective T y
    exact actualMixedPurePower_eval_span hK T g hg hS p
  have H':=finrank_le_of_span_eq_top H
  simpa [Module.finrank_fintype_fun_eq_card] using H'

/-- Genuine algebraic point count for pure-power leading critical systems.
No Bézout, isolated-root, genericity or finite-zero-set premise. -/
theorem actualMixedPurePower_solution_count {n:ℕ}{K:Fin n→ℕ}(hK:∀i,0<K i)
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K i):
    let S:={x:Ambient n|∀i,x i^(K i)=saEval (g i) x}
    Finite S∧Nat.card S≤(∏i:Fin n,K i):=by
  classical
  let S:={x:Ambient n|∀i,x i^(K i)=saEval (g i) x}
  have hFin:S.Finite:=by
    by_contra H
    have Hinf:S.Infinite:=H
    obtain ⟨T,hT,hTf,hCard⟩:=Hinf.exists_subset_ncard_eq ((∏i:Fin n,K i)+1)
    letI:Fintype T:=hTf.fintype
    have H':=actualMixedPurePower_finite_subset_bound hK T g hg (fun x hx=>hT hx)
    rw [←Nat.card_eq_fintype_card] at H'
    change T.ncard≤(∏i:Fin n,K i) at H'
    rw [hCard] at H'
    omega
  letI:Fintype S:=hFin.fintype
  refine ⟨hFin.to_subtype,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact actualMixedPurePower_finite_subset_bound hK S g hg (fun x hx=>hx)

end
end R604
