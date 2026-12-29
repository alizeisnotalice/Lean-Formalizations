module
public import R532.ActualAnnularGreedyEnergy

@[expose] public section
namespace R532
open Set
open scoped BigOperators
noncomputable section
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
variable {ι:Type*}[DecidableEq ι]

theorem annular_inner_list_bound (B:ι→ℝ)(L:List (AnnularProjectionPiece ι H))(w:H)(A:ℝ)
    (h:∀p∈L,|inner ℝ w p.vector|≤A*B p.label):
    |inner ℝ w ((L.map AnnularProjectionPiece.value).sum)|≤
      A*(L.map (AnnularProjectionPiece.cost B)).sum:=by
  induction L with
  | nil=>simp
  | cons p L ih=>
    have hp:=h p (by simp)
    have hL:=ih (fun _ hq=>h _ (by simp[hq]))
    simp only [List.map_cons,List.sum_cons,inner_add_right,AnnularProjectionPiece.value,
      inner_smul_right,AnnularProjectionPiece.cost]
    refine (abs_add_le _ _).trans ?_
    rw[abs_mul]
    change |p.coef| *|inner ℝ w p.vector| +|inner ℝ w (L.map AnnularProjectionPiece.value).sum|≤_
    have H:=mul_le_mul_of_nonneg_left hp (abs_nonneg p.coef)
    calc
      _≤|p.coef| *(A*B p.label)+A*(L.map (AnnularProjectionPiece.cost B)).sum:=add_le_add H hL
      _=_:=by ring

theorem annular_group_test_cross (W:ι→Set H)(B:ι→ℝ)(L:List (AnnularProjectionPiece ι H))
    (hL:∀p∈L,p.vector∈W p.label)(e:ℝ)
    (hCross:∀i j,i≠j→∀u∈W i,∀v∈W j,|inner ℝ u v|≤e*B i*B j)
    (i j:ι)(hij:i≠j)(w:H)(hw:w∈W i):
    |inner ℝ w (annularGroupedValue L j)|≤e*B i*annularGroupedCost B L j:=by
  unfold annularGroupedValue annularGroupedCost
  apply annular_inner_list_bound
  intro p hp
  have H:=List.mem_filter.mp hp
  have hEq:p.label=j:=of_decide_eq_true H.2
  rw[hEq]
  apply hCross i j hij w hw p.vector
  rw[←hEq]
  exact hL p H.1

theorem annular_group_cross (W:ι→Set H)(B:ι→ℝ)(L:List (AnnularProjectionPiece ι H))
    (hL:∀p∈L,p.vector∈W p.label)(e:ℝ)
    (hCross:∀i j,i≠j→∀u∈W i,∀v∈W j,|inner ℝ u v|≤e*B i*B j)
    (i j:ι)(hij:i≠j):
    |inner ℝ (annularGroupedValue L i) (annularGroupedValue L j)|≤
      e*annularGroupedCost B L i*annularGroupedCost B L j:=by
  rw[real_inner_comm]
  have H:|inner ℝ (annularGroupedValue L j) (annularGroupedValue L i)|≤
      (e*annularGroupedCost B L j)*annularGroupedCost B L i:=by
    unfold annularGroupedValue at ⊢
    unfold annularGroupedCost at ⊢
    apply annular_inner_list_bound
    intro p hp
    have hP:=List.mem_filter.mp hp
    have hEq:p.label=i:=of_decide_eq_true hP.2
    have ht:=annular_group_test_cross W B L hL e hCross i j hij p.vector (by rw[←hEq];exact hL p hP.1)
    unfold annularGroupedValue annularGroupedCost at ht
    rw[real_inner_comm,hEq]
    calc
      _≤_:=ht
      _=_:=by ring
  exact H.trans_eq (by ring)

end
end R532
