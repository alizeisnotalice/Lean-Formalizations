module
public import R532.ActualCFJLZTelescoping

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem complex_list_mul_sum {α:Type*}(a:ℂ)(f:α→ℂ)(xs:List α):
    a*(xs.map f).sum=(xs.map fun x=>a*f x).sum:=by
  induction xs with
  |nil=>simp
  |cons x xs ih=>simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem complex_norm_list_sum {α:Type*}(f:α→ℂ)(xs:List α):
    ‖(xs.map f).sum‖≤(xs.map fun x=>‖f x‖).sum:=by
  induction xs with
  |nil=>simp
  |cons x xs ih=>simp only [List.map_cons,List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add_right ih _)

theorem complex_list_range_sum (f:ℕ→ℂ)(n:ℕ):(List.map f (List.range n)).sum=∑j∈Finset.range n,f j:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

structure TreeErrorTerm where
  node:ℕ×ℕ
  cutoff:ℂ
  strictAncestors:List ℂ
  value:ℂ

def TreeErrorTerm.coefficient (e:TreeErrorTerm):ℂ:=(1-e.cutoff)*e.strictAncestors.prod
def TreeErrorTerm.contribution (e:TreeErrorTerm):ℂ:=e.coefficient*e.value

def descendantTerms (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ):ℕ→ℕ→List TreeErrorTerm
  | 0,k=>[⟨(0,k),χ 0 k,[],F k⟩]
  | r+1,k=>⟨(r+1,k),χ (r+1) k,[],rawTree T F (r+1) k⟩::
      (List.range T.branching).flatMap (fun j=>(descendantTerms T F χ r (T.child k j)).map
        (fun e=>{e with strictAncestors:=χ (r+1) k::e.strictAncestors}))

theorem descendantTerms_contribution (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ):
    ∀r k,((descendantTerms T F χ r k).map TreeErrorTerm.contribution).sum=descendantErr T F χ r k:=by
  intro r
  induction r with
  |zero=>intro k; simp [descendantTerms,descendantErr,TreeErrorTerm.contribution,TreeErrorTerm.coefficient]
  |succ r ih=>
    intro k
    simp only [descendantTerms,List.map_cons,List.sum_cons,descendantErr,TreeErrorTerm.contribution,TreeErrorTerm.coefficient,List.prod_nil,mul_one]
    congr 1
    rw [List.map_flatMap,List.flatMap_def,List.sum_flatten]
    -- Each new ancestor multiplies the corresponding child's full term.
    have he(j:ℕ):((descendantTerms T F χ r (T.child k j)).map
      (fun e=>(1-e.cutoff)*(χ (r+1) k*e.strictAncestors.prod)*e.value)).sum=
      χ (r+1) k*descendantErr T F χ r (T.child k j):=by
      rw [←ih]
      unfold TreeErrorTerm.contribution TreeErrorTerm.coefficient
      rw [complex_list_mul_sum]
      congr 2
      funext e; ring
    simp only [List.map_map,Function.comp_def,TreeErrorTerm.contribution,TreeErrorTerm.coefficient,List.prod_cons,he]
    rw [←complex_list_range_sum,complex_list_mul_sum]

def ancestorTerms (a:ℂ):List (ℕ × ℕ × ℂ)→List TreeErrorTerm
  | []=>[]
  | (r,k,χ)::xs=>⟨(r,k),χ,[],a⟩::(ancestorTerms a xs).map
      (fun e=>{e with strictAncestors:=χ::e.strictAncestors})

theorem ancestorTerms_contribution (a:ℂ)(xs:List (ℕ × ℕ × ℂ)):
    ((ancestorTerms a xs).map TreeErrorTerm.contribution).sum=ancestorErr a (xs.map fun x=>x.2.2):=by
  induction xs with
  |nil=>rfl
  |cons x xs ih=>
    obtain ⟨r,k,χ⟩:=x
    simp only [ancestorTerms,List.map_cons,List.sum_cons,ancestorErr,TreeErrorTerm.contribution,TreeErrorTerm.coefficient,List.prod_nil,mul_one]
    congr 1
    rw [←ih,complex_list_mul_sum,List.map_map]
    congr 2
    funext e; simp [TreeErrorTerm.contribution,TreeErrorTerm.coefficient]; ring

def fullTreeTerms (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ)(r k:ℕ)(xs:List (ℕ × ℕ × ℂ)):List TreeErrorTerm:=
    ((descendantTerms T F χ r k).map (fun e=>{e with strictAncestors:=(xs.map fun x=>x.2.2)++e.strictAncestors}))++
    ancestorTerms (rawTree T F r k) xs

theorem actual_full_telescoping_terms (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ)(r k:ℕ)(xs:List (ℕ × ℕ × ℂ)):
    rawTree T F r k=(xs.map fun x=>x.2.2).prod*cutoffTree T F χ r k+
      ((fullTreeTerms T F χ r k xs).map TreeErrorTerm.contribution).sum:=by
  rw [fullTreeTerms,List.map_append,List.sum_append,ancestorTerms_contribution]
  have he:(((descendantTerms T F χ r k).map fun e=>{e with strictAncestors:=(xs.map fun x=>x.2.2)++e.strictAncestors}).map TreeErrorTerm.contribution).sum
      = (xs.map fun x=>x.2.2).prod*((descendantTerms T F χ r k).map TreeErrorTerm.contribution).sum:=by
    rw [complex_list_mul_sum,List.map_map]
    congr 2
    funext e; simp [TreeErrorTerm.contribution,TreeErrorTerm.coefficient,List.prod_append]; ring
  rw [he,descendantTerms_contribution]
  exact actual_full_telescoping T F χ r k (xs.map fun x=>x.2.2)

/-- Exact selected-error versus small-coefficient summation, with one
term per actual path node. -/
theorem actual_tree_terms_error (T:CFJLZTree)(F:ℕ→ℂ)(χ:ℕ→ℕ→ℂ)(r k:ℕ)(xs:List (ℕ × ℕ × ℂ))
    (selected:TreeErrorTerm→Prop){δ B:ℝ}(hδ:0≤δ)(hB:0≤B)
    (hnorm:∀e∈fullTreeTerms T F χ r k xs,‖1-e.cutoff‖≤1∧∀a∈e.strictAncestors,‖a‖≤1)
    (hsmall:∀e∈fullTreeTerms T F χ r k xs,¬selected e→
      (‖1-e.cutoff‖≤δ ∨ ∃a∈e.strictAncestors,‖a‖≤δ))
    (hvalue:∀e∈fullTreeTerms T F χ r k xs,‖e.value‖≤B):
    ‖rawTree T F r k-(xs.map fun x=>x.2.2).prod*cutoffTree T F χ r k‖≤
      ((fullTreeTerms T F χ r k xs).length:ℝ)*(δ*B)+
      (((fullTreeTerms T F χ r k xs).filter selected).map (fun e=>‖e.value‖)).sum:=by
  let ts:=fullTreeTerms T F χ r k xs
  rw [actual_full_telescoping_terms T F χ r k xs,add_sub_cancel_left]
  have h:‖(ts.map TreeErrorTerm.contribution).sum‖≤(ts.map fun e=>‖e.contribution‖).sum:=by
    exact complex_norm_list_sum _ _
  have hb:∀e∈ts,‖e.contribution‖≤δ*B+(if selected e then ‖e.value‖ else 0):=by
    intro e he
    rw [TreeErrorTerm.contribution,TreeErrorTerm.coefficient,norm_mul]
    by_cases hsel:selected e
    · rw [if_pos hsel]
      have hh:‖(1-e.cutoff)*e.strictAncestors.prod‖≤1:=by
        rw [norm_mul]; exact mul_le_one₀ (hnorm e he).1 (norm_nonneg _) (list_norm_prod_le_one _ (hnorm e he).2)
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (le_add_of_nonneg_left (mul_nonneg hδ hB))
    · rw [if_neg hsel,add_zero]
      exact mul_le_mul (discarded_coefficient_bound _ _ (hnorm e he).2 hδ (hnorm e he).1 (hsmall e he hsel))
        (hvalue e he) (norm_nonneg _) hδ
  apply h.trans
  have hsum:∀ls:List TreeErrorTerm,(∀e∈ls,‖e.contribution‖≤δ*B+(if selected e then ‖e.value‖ else 0))→
      (ls.map fun e=>‖e.contribution‖).sum≤(ls.length:ℝ)*(δ*B)+((ls.filter selected).map (fun e=>‖e.value‖)).sum:=by
    intro ls
    induction ls with
    |nil=>simp
    |cons e ls ih=>
      intro h
      have he:=h e (by simp)
      have hh:=ih (fun e he=>h e (by simp [he]))
      by_cases hsel:selected e
      · simp [List.filter_cons,hsel] at he ⊢
        linarith
      · simp [List.filter_cons,hsel] at he ⊢
        linarith
  exact hsum ts hb

end
end R532.Decoupling
