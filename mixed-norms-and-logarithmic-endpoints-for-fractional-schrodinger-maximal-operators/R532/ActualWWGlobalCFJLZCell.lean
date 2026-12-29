module
public import R532.ActualWWGlobalCFJLZUnion
public import R532.ActualWWGlobalChartLine

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- A physical incidence row inside a radius-R horizontal window meets
at most 65 actual R-parent cells. -/
theorem wwCFJLZ_parent_cells (n m:ℕ)(p:GridPoint)(hp:inBox (n+m) p)
    (W:Finset TubeLabel)(a:ℝ)
    (hInc:∀T ∈ W,incidence (delta (n+m)) 4 p T)
    (hWin:∀T ∈ W,|gridX (delta (n+m)) T-a| ≤ delta n):
    ((W.image (coarseLabel m)).card:ℝ) ≤ 65:=by
  let R:=delta n
  let d:=delta (n+m)
  let Q:=W.image (coarseLabel m)
  let X:=Q.image Prod.fst
  let Y:=Q.image Prod.snd
  have hR:0<R:=delta_pos _
  have hd:0<d:=delta_pos _
  have hdR:d ≤ R:=delta_add_le_left _ _
  have hP:0 ≤ gridY d p∧gridY d p ≤ 1:=by
    have h0:(0:ℝ) ≤ (p.2:ℝ):=by exact_mod_cast hp.2.2.1
    have h1:(p.2:ℝ) ≤ (gridBase (n+m):ℝ):=by exact_mod_cast hp.2.2.2.le
    unfold gridY
    exact ⟨mul_nonneg hd.le h0,(mul_le_mul_of_nonneg_left h1 hd.le).trans_eq (delta_mul_base _)⟩
  have hX:∀j ∈ X,|R*(j:ℝ)-a| ≤ 2*R:=by
    intro j hj
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hS
    have H:=offsets_general n m T
    change |gridX R (coarseLabel m T)-a| ≤ 2*R
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hWin T hT)).1,H.2.1],by linarith [(abs_le.mp (hWin T hT)).2,H.1]⟩
  have hY:∀j ∈ Y,|R*(j:ℝ)-(gridX d p-a*gridY d p)| ≤ 6*R:=by
    intro j hj
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hS
    have H:=offsets_general n m T
    have hIT:=hInc T hT
    change |gridX d T*gridY d p+gridY d T-gridX d p| ≤ 4*d at hIT
    have hB:|(gridX d T-a)*gridY d p| ≤ R:=by
      rw [abs_mul,abs_of_nonneg hP.1]
      exact (mul_le_mul (hWin T hT) hP.2 hP.1 hR.le).trans_eq (by ring)
    change |gridY R (coarseLabel m T)-(gridX d p-a*gridY d p)| ≤ 6*R
    have hE:gridY R (coarseLabel m T)-(gridX d p-a*gridY d p)=
        (gridY R (coarseLabel m T)-gridY d T)+(gridX d T*gridY d p+gridY d T-gridX d p)-(gridX d T-a)*gridY d p:=by ring
    rw [hE]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hIT).1,(abs_le.mp hIT).2,(abs_le.mp hB).1,(abs_le.mp hB).2,H.2.2.1,H.2.2.2]
  have hXC:=integer_interval_count R hR a (2*R) (by positivity) X hX
  have hYC:=integer_interval_count R hR (gridX d p-a*gridY d p) (6*R) (by positivity) Y hY
  have hXC':(X.card:ℝ) ≤ 5:=by convert hXC using 1 <;> field_simp [hR.ne'] <;> ring
  have hYC':(Y.card:ℝ) ≤ 13:=by convert hYC using 1 <;> field_simp [hR.ne'] <;> ring
  have hSub:Q⊆X.product Y:=fun T hT=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hT,Finset.mem_image_of_mem _ hT⟩
  have hCard:(Q.card:ℝ) ≤ X.card*Y.card:=by exact_mod_cast (Finset.card_le_card hSub).trans_eq (Finset.card_product X Y)
  exact hCard.trans ((mul_le_mul hXC' hYC' (Nat.cast_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem wwCFJLZ_choose_parent (n m:ℕ)(p:GridPoint)(hp:inBox (n+m) p)
    (W:Finset TubeLabel)(hW:W.Nonempty)(a:ℝ)
    (hInc:∀T ∈ W,incidence (delta (n+m)) 4 p T)
    (hWin:∀T ∈ W,|gridX (delta (n+m)) T-a| ≤ delta n):
    ∃Q ∈ W.image (coarseLabel m),∃V⊆W,V=(W.filter (fun T=>coarseLabel m T=Q))∧
      (W.card:ℝ) ≤ 65*V.card∧V.Nonempty:=by
  let S:=W.image (coarseLabel m)
  let f:=fun Q:TubeLabel=>(W.filter (fun T=>coarseLabel m T=Q)).card
  obtain ⟨Q,hQ,hMax⟩:=Finset.exists_max_image S f (hW.image _)
  let V:=W.filter (fun T=>coarseLabel m T=Q)
  have hSum:W.card=∑q∈S,f q:=Finset.card_eq_sum_card_image _ _
  have hCard:W.card ≤ S.card*V.card:=by
    rw [hSum];exact (Finset.sum_le_sum (fun q hq=>hMax q hq)).trans_eq (by simp [f,V])
  have HC:=wwCFJLZ_parent_cells n m p hp W a hInc hWin
  have H:(W.card:ℝ) ≤ 65*V.card:=(by exact_mod_cast hCard : (W.card:ℝ) ≤ (S.card:ℝ)*V.card).trans
      (mul_le_mul_of_nonneg_right HC (Nat.cast_nonneg _))
  have hV:V.Nonempty:=by
    apply Finset.card_pos.mp
    have hW':0<(W.card:ℝ):=by exact_mod_cast hW.card_pos
    by_contra! h
    have hZ:V.card=0:=by omega
    rw [hZ,Nat.cast_zero,mul_zero] at H
    linarith
  exact ⟨Q,hQ,V,Finset.filter_subset _ _,rfl,H,hV⟩

end
end R532.OS29
