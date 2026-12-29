module
public import R532.ActualAnnularGreedyGrouping

@[expose] public section
namespace R532
open Set
open scoped BigOperators
noncomputable section
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
variable {ι:Type*}[DecidableEq ι]

theorem annular_group_partition {A:Type*}[AddCommMonoid A]
    (L:List (AnnularProjectionPiece ι H))(f:AnnularProjectionPiece ι H→A)(i:ι):
    (L.map f).sum=((L.filter (fun p=>p.label=i)).map f).sum+
      ((L.filter (fun p=>p.label≠i)).map f).sum:=by
  induction L with
  | nil=>simp
  | cons p L ih=>
    by_cases h:p.label=i
    · simp [h,ih,add_assoc]
    · simp [h,ih,add_comm,add_left_comm]

/-- The residual outside the own square is controlled on every test,
even for a label never selected by the greedy finite sequence. -/
theorem annular_group_residual (W:ι→Set H)(B:ι→ℝ)(L:List (AnnularProjectionPiece ι H))
    (hL:∀p∈L,p.vector∈W p.label)(hB:∀i,0≤B i)(e:ℝ)(he:0≤e)
    (hCross:∀i j,i≠j→∀u∈W i,∀v∈W j,|inner ℝ u v|≤e*B i*B j)
    (g r:H)(hg:g=r+(L.map AnnularProjectionPiece.value).sum)
    (i:ι)(w:H)(hw:w∈W i):
    |inner ℝ w (g-annularGroupedValue L i)|≤
      |inner ℝ w r|+e*B i*(L.map (AnnularProjectionPiece.cost B)).sum:=by
  let T:=L.filter (fun p=>p.label≠i)
  have ht:∀p∈T,|inner ℝ w p.vector|≤e*B i*B p.label:=by
    intro p hp
    have H:=List.mem_filter.mp hp
    exact hCross i p.label (Ne.symm (of_decide_eq_true H.2)) w hw p.vector (hL p H.1)
  have H:=annular_inner_list_bound B T w (e*B i) ht
  have heq:g-annularGroupedValue L i=r+(T.map AnnularProjectionPiece.value).sum:=by
    rw[hg,annular_group_partition L AnnularProjectionPiece.value i]
    unfold annularGroupedValue T
    abel
  have hcost:(T.map (AnnularProjectionPiece.cost B)).sum≤(L.map (AnnularProjectionPiece.cost B)).sum:=by
    rw[annular_group_partition L (AnnularProjectionPiece.cost B) i]
    have H:=annularGroupedCost_nonneg B hB L i
    unfold annularGroupedCost at H
    dsimp[T]
    linarith
  rw[heq,inner_add_right]
  exact (abs_add_le _ _).trans (add_le_add_right
    (H.trans (mul_le_mul_of_nonneg_left hcost (mul_nonneg he (hB i)))) _)

/-- Actual H-space localization theorem of the nine-square step:
one selected finite family, simultaneous error for all possible tests,
and no multiplicity factor in the energy. -/
theorem annularGreedy_localization (W:ι→Set H)(B:ι→ℝ)(m C e:ℝ)
    (hm:0<m)(hC:0<C)(he:0≤e)(hB:∀i,0<B i)
    (hW:∀i w,w∈W i→‖w‖≤C*B i)
    (hCross:∀i j,i≠j→∀u∈W i,∀v∈W j,|inner ℝ u v|≤e*B i*B j)
    (g:H)(hg:‖g‖≤1):
    ∃L:List (AnnularProjectionPiece ι H),
      (∀p∈L,p.vector∈W p.label) ∧
      (L.map (AnnularProjectionPiece.cost B)).sum≤m ∧
      (∑i∈(L.map AnnularProjectionPiece.label).toFinset,‖annularGroupedValue L i‖^2)≤4+e*m^2 ∧
      (∀i w,w∈W i→|inner ℝ w (g-annularGroupedValue L i)|≤B i/m+e*B i*m):=by
  obtain ⟨L,r,hL,hr,hS,hP⟩:=annularGreedy_finite W B m C hm hC hB hW g
  let S:Finset ι:=(L.map AnnularProjectionPiece.label).toFinset
  have hmem:∀p∈L,p.label∈S:=by
    intro p hp
    simp only [S,List.mem_toFinset,List.mem_map];exact ⟨p,hp,rfl⟩
  have hgn:‖g‖^2≤1:=by nlinarith [norm_nonneg g]
  have hc0:0≤(L.map (AnnularProjectionPiece.cost B)).sum:=by
    rw[←annularGroupedCost_sum B S L hmem]
    exact Finset.sum_nonneg fun i hi=>annularGroupedCost_nonneg B (fun i=>(hB i).le) L i
  have hc1:(L.map (AnnularProjectionPiece.cost B)).sum≤m:=by
    have H:(L.map (AnnularProjectionPiece.cost B)).sum/m≤1:=by
      linarith [sq_nonneg ‖r‖]
    have HE: (L.map (AnnularProjectionPiece.cost B)).sum≤1*m:=(div_le_iff₀ hm).mp H
    simpa only [one_mul] using HE
  have hRn:‖r‖≤1:=by
    have H:=div_nonneg hc0 hm.le
    nlinarith [norm_nonneg r]
  refine ⟨L,hL,hc1,?_,?_⟩
  · have HE:=annular_finite_group_energy S (annularGroupedValue L) (annularGroupedCost B L) e he
      (fun i _=>annularGroupedCost_nonneg B (fun i=>(hB i).le) L i)
      (fun i _ j _ hij=>annular_group_cross W B L hL e hCross i j hij)
    have hV:‖∑i∈S,annularGroupedValue L i‖≤2:=by
      rw[annularGroupedValue_sum S L hmem]
      have hE:(L.map AnnularProjectionPiece.value).sum=g-r:=by rw[hr];abel
      rw[hE]
      exact (norm_sub_le g r).trans (by linarith)
    rw[annularGroupedCost_sum B S L hmem] at HE
    refine HE.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ he))
    · nlinarith [norm_nonneg (∑i∈S,annularGroupedValue L i)]
    · nlinarith
  · intro i w hw
    exact (annular_group_residual W B L hL (fun i=>(hB i).le) e he hCross g r hr i w hw).trans
      (add_le_add (hS i w hw) (mul_le_mul_of_nonneg_left hc1 (mul_nonneg he (hB i).le)))

end
end R532
