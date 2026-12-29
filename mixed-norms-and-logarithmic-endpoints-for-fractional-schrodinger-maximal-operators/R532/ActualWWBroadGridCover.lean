module
public import R532.ActualWWPhysicalCellChart

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- True crossing separation for approximate grid incidences.
The actual incidence errors are paid at the finest scale. -/
theorem ww_actual_grid_crossing_distance (n m:ℕ){C α:ℝ}(hC:0 ≤ C)(hα:0 < α)
    (p a b:GridPoint)(T S:TubeLabel)
    (hI:incidence (delta (n+m)) C p T)(hJ:incidence (delta (n+m)) C p S)
    (hA:incidence (delta (n+m)) C a T)(hB:incidence (delta (n+m)) C b S)
    (hS:|gridX (delta (n+m)) S| ≤ 1)
    (hSep:α ≤ |gridY (delta (n+m)) a-gridY (delta (n+m)) p|)
    (hCell:coarseLabel m a=coarseLabel m b):
    |gridX (delta (n+m)) T-gridX (delta (n+m)) S| ≤ (2+4*C)*delta n/α:=by
  let d:=delta (n+m)
  let v:=delta n
  let x:=gridX d T
  let y:=gridX d S
  let e:=fun (q:GridPoint)(U:TubeLabel)=>gridX d U*gridY d q+gridY d U-gridX d q
  have h1:|e p T| ≤ C*d:=hI
  have h2:|e p S| ≤ C*d:=hJ
  have h3:|e a T| ≤ C*d:=hA
  have h4:|e b S| ≤ C*d:=hB
  have hAB:=offsets_general n m a
  have hBB:=offsets_general n m b
  rw[hCell] at hAB
  have hX:|gridX d a-gridX d b| ≤ v:=abs_le.mpr ⟨by linarith [hAB.1,hAB.2.1,hBB.1,hBB.2.1],
    by linarith [hAB.1,hAB.2.1,hBB.1,hBB.2.1]⟩
  have hY:|gridY d a-gridY d b| ≤ v:=abs_le.mpr ⟨by linarith [hAB.2.2.1,hAB.2.2.2,hBB.2.2.1,hBB.2.2.2],
    by linarith [hAB.2.2.1,hAB.2.2.2,hBB.2.2.1,hBB.2.2.2]⟩
  have hY':|y*(gridY d a-gridY d b)| ≤ v:=by
    rw[abs_mul];exact (mul_le_mul hS hY (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have he:(gridY d a-gridY d p)*(x-y)=
      (gridX d a-gridX d b)-y*(gridY d a-gridY d b)+(e a T-e p T)-(e b S-e p S):=by
    dsimp[e,x,y];ring
  have hD:d ≤ v:=delta_add_le_left n m
  have H:|(gridY d a-gridY d p)*(x-y)| ≤ (2+4*C)*v:=by
    rw[he]
    have hV: C*d ≤ C*v:=mul_le_mul_of_nonneg_left hD hC
    obtain ⟨ha,hb⟩:=abs_le.mp hX
    obtain ⟨hc,hd⟩:=abs_le.mp hY'
    obtain ⟨he₁,he₂⟩:=abs_le.mp h1
    obtain ⟨hf₁,hf₂⟩:=abs_le.mp h2
    obtain ⟨hg₁,hg₂⟩:=abs_le.mp h3
    obtain ⟨hh₁,hh₂⟩:=abs_le.mp h4
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw[abs_mul] at H
  apply (le_div_iff₀ hα).2
  exact (show |x-y| *α ≤ |gridY d a-gridY d p| *|x-y| by rw[mul_comm (|x-y|) α]; exact mul_le_mul_of_nonneg_right hSep (abs_nonneg _)).trans H

/-- Actual lower cover bound for local line-segment labels on
every dyadic parent scale. S is an actual retained reference row
and each of its points has a genuine broad partner in P. -/
theorem ww_actual_grid_broad_cover (n m:ℕ){C α s A:ℝ}
    (hC:0 ≤ C)(hα:0 < α)(hα1:α ≤ 1)(hs:0 ≤ s)(hA:0 < A)
    (P:Finset GridPoint)(p:GridPoint)(S:Finset TubeLabel)(hS:S.Nonempty)
    (hInc:∀T∈S,incidence (delta (n+m)) C p T ∧ |gridX (delta (n+m)) T| ≤ 1)
    (hPartner:∀T∈S,∃q∈P,incidence (delta (n+m)) C q T ∧
      α ≤ |gridY (delta (n+m)) q-gridY (delta (n+m)) p|)
    (hNC:slopeNC (delta (n+m)) s A S):
    1 ≤ ((P.image (coarseLabel m)).card:ℝ)*A*((2+4*C)*delta n/α)^s:=by
  classical
  let d:=delta (n+m)
  let R:=(2+4*C)*delta n/α
  have hd:0 < d:=delta_pos _
  have hv:0 < delta n:=delta_pos _
  have hR:d ≤ R:=by
    apply (le_div_iff₀ hα).2
    calc
      d*α ≤ d:=mul_le_of_le_one_right hd.le hα1
      _ ≤ delta n:=delta_add_le_left n m
      _ ≤ _:=by nlinarith only [mul_nonneg hC hv.le,hv.le]
  let q:=fun T:TubeLabel=>if hT:T∈S then (hPartner T hT).choose else 0
  have hq:∀T∈S,q T∈P∧incidence d C (q T) T∧α ≤ |gridY d (q T)-gridY d p|:=by
    intro T hT;dsimp[q];rw[dif_pos hT];exact (hPartner T hT).choose_spec
  let f:=fun T=>coarseLabel m (q T)
  have hImage:S.image f⊆P.image (coarseLabel m):=by
    intro z hz
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ (hq T hT).1
  have hFib:∀z∈S.image f,((S.filter (fun T=>f T=z)).card:ℝ) ≤ A*R^s*S.card:=by
    intro z hz
    obtain ⟨T,hT,hzT⟩:=Finset.mem_image.mp hz
    have hSub:S.filter (fun U=>f U=z)⊆S.filter (fun U=>|gridX d U-gridX d T| ≤ R):=by
      intro U hU
      obtain ⟨hUS,he⟩:=Finset.mem_filter.mp hU
      refine Finset.mem_filter.mpr ⟨hUS,?_⟩
      exact ww_actual_grid_crossing_distance n m hC hα p (q U) (q T) U T
        (hInc U hUS).1 (hInc T hT).1 (hq U hUS).2.1 (hq T hT).2.1 (hInc T hT).2
        (hq U hUS).2.2 (he.trans hzT.symm)
    exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ) ≤ _).trans (hNC (gridX d T) R hR)
  have hSum:(S.card:ℝ) ≤ ((P.image (coarseLabel m)).card:ℝ)*A*R^s*S.card:=by
    calc
      _=∑z∈S.image f,((S.filter (fun T=>f T=z)).card:ℝ):=by rw [←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image f S
      _ ≤ ∑z∈S.image f,A*R^s*S.card:=Finset.sum_le_sum hFib
      _ ≤ ∑z∈P.image (coarseLabel m),A*R^s*S.card:=Finset.sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _=>by positivity)
      _=_:=by simp [nsmul_eq_mul];ring
  have hPos:0 < (S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hS
  exact (mul_le_mul_iff_of_pos_right hPos).1 (by simpa only [one_mul] using hSum)

end
end R532.OS29
