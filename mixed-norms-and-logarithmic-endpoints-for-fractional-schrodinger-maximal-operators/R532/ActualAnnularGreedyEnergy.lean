module
public import R532.ActualAnnularGreedyFinite

@[expose] public section
namespace R532
open Set
open scoped BigOperators
noncomputable section

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
variable {ι:Type*}[DecidableEq ι]

def annularGroupedValue (L:List (AnnularProjectionPiece ι H))(i:ι):H:=
  ((L.filter (fun p=>p.label=i)).map AnnularProjectionPiece.value).sum

def annularGroupedCost (B:ι→ℝ)(L:List (AnnularProjectionPiece ι H))(i:ι):ℝ:=
  ((L.filter (fun p=>p.label=i)).map (AnnularProjectionPiece.cost B)).sum

theorem annularGroupedValue_sum (S:Finset ι)(L:List (AnnularProjectionPiece ι H))
    (h:∀p∈L,p.label∈S):
    ∑i∈S,annularGroupedValue L i=(L.map AnnularProjectionPiece.value).sum:=by
  induction L with
  | nil=>simp[annularGroupedValue]
  | cons p L ih=>
    have hp:=h p (by simp)
    have hL:∀q∈L,q.label∈S:=fun q hq=>h q (by simp[hq])
    have he:∀i,annularGroupedValue (p::L) i=
      (if p.label=i then p.value else 0)+annularGroupedValue L i:=by
      intro i
      unfold annularGroupedValue
      by_cases H:p.label=i <;> simp[H]
    simp only [he,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw[ih hL]
    congr 1
    rw[←Finset.sum_filter]
    have hf:S.filter (fun i=>p.label=i)={p.label}:=by
      ext i;simp [eq_comm (a:=p.label)];intro h;subst i;exact hp
    rw[hf];simp

theorem annularGroupedCost_sum (B:ι→ℝ)(S:Finset ι)(L:List (AnnularProjectionPiece ι H))
    (h:∀p∈L,p.label∈S):
    ∑i∈S,annularGroupedCost B L i=(L.map (AnnularProjectionPiece.cost B)).sum:=by
  induction L with
  | nil=>simp[annularGroupedCost]
  | cons p L ih=>
    have hp:=h p (by simp)
    have hL:∀q∈L,q.label∈S:=fun q hq=>h q (by simp[hq])
    have he:∀i,annularGroupedCost B (p::L) i=
      (if p.label=i then p.cost B else 0)+annularGroupedCost B L i:=by
      intro i
      unfold annularGroupedCost
      by_cases H:p.label=i <;> simp[H]
    simp only [he,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw[ih hL]
    congr 1
    rw[←Finset.sum_filter]
    have hf:S.filter (fun i=>p.label=i)={p.label}:=by
      ext i;simp [eq_comm (a:=p.label)];intro h;subst i;exact hp
    rw[hf];simp

theorem annularGroupedCost_nonneg (B:ι→ℝ)(hB:∀i,0≤B i)
    (L:List (AnnularProjectionPiece ι H))(i:ι):
    0≤annularGroupedCost B L i:=by
  unfold annularGroupedCost
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
  exact mul_nonneg (abs_nonneg _) (hB _)

/-- The exact almost-orthogonal estimate: off-diagonal test pairing
enters only as a total coefficient budget, not the number of squares. -/
theorem annular_finite_group_energy (S:Finset ι)(g:ι→H)(u:ι→ℝ)(e:ℝ)
    (he:0≤e)(hu:∀i∈S,0≤u i)
    (hCross:∀i∈S,∀j∈S,i≠j→|inner ℝ (g i) (g j)|≤e*u i*u j):
    ∑i∈S,‖g i‖^2 ≤ ‖∑i∈S,g i‖^2+e*(∑i∈S,u i)^2:=by
  have hi:∀i∈S,‖g i‖^2≤∑j∈S,(inner ℝ (g i) (g j)+e*u i*u j):=by
    intro i hi
    have hloc:∀j∈S,(if j=i then ‖g i‖^2 else 0) ≤ inner ℝ (g i) (g j)+e*u i*u j:=by
      intro j hj
      by_cases H:j=i
      · subst j
        simp only [if_true,real_inner_self_eq_norm_sq]
        have H':0≤e*u i*u i:=mul_nonneg (mul_nonneg he (hu i hi)) (hu i hi)
        linarith
      · simp only [if_neg H]
        have hh:=hCross i hi j hj (Ne.symm H)
        linarith [neg_abs_le (inner ℝ (g i) (g j))]
    have hsum:=Finset.sum_le_sum hloc
    rw[Finset.sum_ite_eq' _ i] at hsum
    simpa [hi] using hsum
  have H:=Finset.sum_le_sum hi
  refine H.trans_eq ?_
  simp_rw[Finset.sum_add_distrib,←inner_sum,←Finset.mul_sum,←sum_inner]
  rw[real_inner_self_eq_norm_sq]
  have heq:∑i∈S,e*u i*(∑j∈S,u j)= e*(∑i∈S,u i)^2:=by
    simp_rw[mul_assoc]
    rw[←Finset.mul_sum,sq,Finset.sum_mul]
  rw[heq]

end
end R532
