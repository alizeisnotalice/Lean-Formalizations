module
public import R604.ActualMixedComponentReduction
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualEvalOnSet {n:ℕ}(S:Set (Ambient n)):
    MvPolynomial (Fin n) ℝ→ₗ[ℝ](S→ℝ) where
  toFun:=fun p x=>saEval p x.val
  map_add':=by intro p q;ext x;exact map_add _ _ _
  map_smul':=by
    intro c p
    ext x
    change saEval (c • p) x.val=c*saEval p x.val
    unfold saEval
    rw [Algebra.smul_def,map_mul]
    change (MvPolynomial.eval (fun i=>x.val i) (MvPolynomial.C c))*_=_
    rw [MvPolynomial.eval_C]

def actualBoxExponent {n K:ℕ}(u:Fin n→Fin K):Fin n→₀ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>(u i).val)

def actualBoxMonomialEval {n K:ℕ}(S:Set (Ambient n))(u:Fin n→Fin K):S→ℝ:=
  actualEvalOnSet S (MvPolynomial.monomial (actualBoxExponent u) 1)

theorem actualExponentWeight_add {n:ℕ}(u v:Fin n→₀ℕ):
    (u+v).sum (fun _ j=>j)=u.sum (fun _ j=>j)+v.sum (fun _ j=>j):=
  Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)

theorem actualPurePower_eval_span {n K:ℕ}(hK:0<K)(S:Set (Ambient n))
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K)
    (hS:∀x∈S,∀i,x i^K=saEval (g i) x):
    ∀p:MvPolynomial (Fin n) ℝ,actualEvalOnSet S p∈
       Submodule.span ℝ (Set.range (actualBoxMonomialEval (K:=K) S)):=by
  let V:=Submodule.span ℝ (Set.range (actualBoxMonomialEval (K:=K) S))
  let M:=actualEvalOnSet S
  have H:∀d:ℕ,∀u:Fin n→₀ℕ,u.sum (fun _ j=>j)=d→
      ∀c:ℝ,M (MvPolynomial.monomial u c)∈V:=by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih=>
      intro u hu c
      by_cases h:∀i,u i<K
      · let v:Fin n→Fin K:=fun i=>⟨u i,h i⟩
        have hv:actualBoxExponent v=u:=by ext i;rfl
        have H1:M (MvPolynomial.monomial u 1)∈V:=by
          change _∈Submodule.span ℝ (Set.range (actualBoxMonomialEval (K:=K) S))
          exact Submodule.subset_span ⟨v,by unfold actualBoxMonomialEval;rw [hv]⟩
        have H2:=V.smul_mem c H1
        rw [←map_smul] at H2
        simpa [MvPolynomial.smul_monomial] using H2
      · push_neg at h
        obtain ⟨i,hi⟩:=h
        let w:=u-Finsupp.single i K
        have hLE:Finsupp.single i K≤u:=by
          intro j;by_cases hj:j=i
          · subst j;simpa using hi
          · simp [Finsupp.single_eq_of_ne hj]
        have hEq:w+Finsupp.single i K=u:=tsub_add_cancel_of_le hLE
        have hWeight:w.sum (fun _ j=>j)+K=d:=by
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

/-- Finite point interpolation in actual ambient coordinates. -/
theorem actualEvalOnFinite_surjective {n:ℕ}(T:Set (Ambient n))[Fintype T]:
    Function.Surjective (actualEvalOnSet T):=by
  classical
  intro y
  have hSep:∀x z:T,x≠z→∃i:Fin n,x.val i≠z.val i:=by
    intro x z h
    by_contra hh
    push_neg at hh
    apply h
    apply Subtype.ext
    ext i
    exact hh i
  let dPoly:T→MvPolynomial (Fin n) ℝ:=fun z=>∑i:Fin n,(MvPolynomial.X i-MvPolynomial.C (z.val i))^2
  have hd:∀x z:T,saEval (dPoly z) x.val=∑i:Fin n,(x.val i-z.val i)^2:=by
    intro x z
    unfold dPoly saEval
    simp [map_sum,map_pow,map_sub]
  have hd0:∀x:T,saEval (dPoly x) x.val=0:=by intro x;rw [hd];simp
  have hdPos:∀x z:T,x≠z→0<saEval (dPoly z) x.val:=by
    intro x z h
    obtain ⟨i,hi⟩:=hSep x z h
    rw [hd]
    have H:(x.val i-z.val i)^2≤∑j:Fin n,(x.val j-z.val j)^2:=
      Finset.single_le_sum (f:=fun j:Fin n=>(x.val j-z.val j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le H
  let P:T→MvPolynomial (Fin n) ℝ:=fun x=>
    ∏z∈(Finset.univ:Finset T).erase x,
      MvPolynomial.C (saEval (dPoly z) x.val)⁻¹*dPoly z
  have hP:∀x z:T,saEval (P x) z.val=if z=x then 1 else 0:=by
    intro x z
    by_cases h:z=x
    · subst z
      unfold P
      rw [if_pos rfl]
      change MvPolynomial.eval _ _=1
      rw [map_prod]
      apply Finset.prod_eq_one
      intro j hj
      rw [map_mul,MvPolynomial.eval_C]
      exact inv_mul_cancel₀ ((hdPos x j ((Finset.mem_erase.mp hj).1.symm)).ne')
    · rw [if_neg h]
      unfold P
      change MvPolynomial.eval _ _=0
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      rw [map_mul,MvPolynomial.eval_C]
      change _*saEval (dPoly z) z.val=0
      rw [hd0,mul_zero]
  refine ⟨∑x:T,MvPolynomial.C (y x)*P x,?_⟩
  funext z
  change saEval _ z.val=y z
  unfold saEval
  rw [map_sum]
  simp only [map_mul,MvPolynomial.eval_C]
  change (∑x:T,y x*saEval (P x) z.val)=y z
  simp_rw [hP]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b hb hne
    simp [hne.symm]
  · simp

theorem actualPurePower_finite_subset_bound {n K:ℕ}(hK:0<K)(T:Set (Ambient n))[Fintype T]
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K)
    (hS:∀x∈T,∀i,x i^K=saEval (g i) x):
    Fintype.card T≤K^n:=by
  have H:Submodule.span ℝ (Set.range (actualBoxMonomialEval (K:=K) T))=⊤:=by
    apply top_unique
    intro y hy
    obtain ⟨p,rfl⟩:=actualEvalOnFinite_surjective T y
    exact actualPurePower_eval_span hK T g hg hS p
  have H':=finrank_le_of_span_eq_top H
  simpa [Module.finrank_fintype_fun_eq_card] using H'

/-- Genuine algebraic point count for pure-power leading critical systems.
No Bézout, isolated-root, genericity or finite-zero-set premise. -/
theorem actualPurePower_solution_count {n K:ℕ}(hK:0<K)
    (g:Fin n→MvPolynomial (Fin n) ℝ)(hg:∀i,(g i).totalDegree<K):
    let S:={x:Ambient n|∀i,x i^K=saEval (g i) x}
    Finite S∧Nat.card S≤K^n:=by
  classical
  let S:={x:Ambient n|∀i,x i^K=saEval (g i) x}
  have hFin:S.Finite:=by
    by_contra H
    have Hinf:S.Infinite:=H
    obtain ⟨T,hT,hTf,hCard⟩:=Hinf.exists_subset_ncard_eq (K^n+1)
    letI:Fintype T:=hTf.fintype
    have H':=actualPurePower_finite_subset_bound hK T g hg (fun x hx=>hT hx)
    rw [←Nat.card_eq_fintype_card] at H'
    change T.ncard≤K^n at H'
    rw [hCard] at H'
    omega
  letI:Fintype S:=hFin.fintype
  refine ⟨hFin.to_subtype,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact actualPurePower_finite_subset_bound hK S g hg (fun x hx=>hx)

end
end R604
