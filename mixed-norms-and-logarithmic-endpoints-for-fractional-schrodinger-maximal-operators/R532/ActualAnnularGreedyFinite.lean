module
public import R532.ActualAnnularGreedyProjection

@[expose] public section
namespace R532
open Set
noncomputable section

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
variable {ι:Type*}

structure AnnularProjectionPiece (ι H:Type*) where
  label : ι
  coef : ℝ
  vector : H

def AnnularProjectionPiece.value (p:AnnularProjectionPiece ι H):H:=p.coef • p.vector
def AnnularProjectionPiece.cost (B:ι→ℝ)(p:AnnularProjectionPiece ι H):ℝ:=|p.coef| *B p.label

/-- Finite greedy localization for all tests at once. The stopping
argument uses a strict, quantitative drop and does not assert that a
maximizing test is attained. Both the energy and weighted coefficient
budget are preserved exactly. -/
theorem annularGreedy_finite (W:ι→Set H)(B:ι→ℝ)(m C:ℝ)
    (hm:0<m)(hC:0<C)(hB:∀i,0<B i)(hW:∀i w,w∈W i→‖w‖≤C*B i)
    (g:H):
    ∃L:List (AnnularProjectionPiece ι H),∃r:H,
      (∀p∈L,p.vector∈W p.label) ∧
      g=r+(L.map AnnularProjectionPiece.value).sum ∧
      (∀i w,w∈W i→|inner ℝ w r|≤B i/m) ∧
      ‖r‖^2+(L.map (AnnularProjectionPiece.cost B)).sum/m≤‖g‖^2:=by
  classical
  let d:ℝ:=((C*m)⁻¹)^2
  have hd:0<d:=sq_pos_of_pos (inv_pos.mpr (mul_pos hC hm))
  have hmain:∀N:ℕ,∀g:H,‖g‖^2<(N:ℝ)*d→
      ∃L:List (AnnularProjectionPiece ι H),∃r:H,
        (∀p∈L,p.vector∈W p.label) ∧
        g=r+(L.map AnnularProjectionPiece.value).sum ∧
        (∀i w,w∈W i→|inner ℝ w r|≤B i/m) ∧
        ‖r‖^2+(L.map (AnnularProjectionPiece.cost B)).sum/m≤‖g‖^2:=by
    intro N
    induction N with
    | zero=>
      intro g hg
      simp only [Nat.cast_zero,zero_mul] at hg
      exact (not_lt_of_ge (sq_nonneg ‖g‖) hg).elim
    | succ N ih=>
      intro g hg
      by_cases ht:∀i w,w∈W i→|inner ℝ w g|≤B i/m
      · exact ⟨[],g,by simp,by simp,ht,by simp⟩
      · push_neg at ht
        obtain ⟨i,w,hw,hbad⟩:=ht
        let c:=annularProjectionCoeff g w
        let g':=g-c • w
        have HB:=annularProjection_budget g w m (B i) C hm (hB i) hC (hW i w hw) hbad
        have hdrop:d<‖g‖^2-‖g'‖^2:=HB.2.1
        have hcost:|c| *B i/m≤‖g‖^2-‖g'‖^2:=HB.2.2
        have hg':‖g'‖^2<(N:ℝ)*d:=by push_cast at hg;linarith
        obtain ⟨L,r,hL,hr,hS,hP⟩:=ih g' hg'
        let p:AnnularProjectionPiece ι H:=⟨i,c,w⟩
        refine ⟨p::L,r,?_,?_,hS,?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl|hq
          · exact hw
          · exact hL q hq
        · have hgEq:g=g'+c • w:=by dsimp[g'];abel
          rw[hgEq,hr]
          simp [p,AnnularProjectionPiece.value]
          abel
        · simp only [List.map_cons,List.sum_cons,AnnularProjectionPiece.cost,p]
          rw[add_div]
          linarith
  obtain ⟨N,hN⟩:=exists_nat_gt (‖g‖^2/d)
  exact hmain N g ((div_lt_iff₀ hd).mp hN)

end
end R532
