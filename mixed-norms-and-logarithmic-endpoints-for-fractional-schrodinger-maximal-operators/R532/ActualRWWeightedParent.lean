module
public import R532.ActualRWAbsoluteCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwWeightTotal (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ):ℝ:=∑p∈P,v p

def rwWeightedParentMass (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(S:ℕ)(q:ℤ×ℤ):ℝ:=
  ∑p∈P.filter (fun p=>rwParent S p=q),v p

theorem rwParent_coordinate_near {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p q:ℤ×ℤ}
    (h:rwCornerDistance δ p q≤(S:ℝ)*δ):
    (rwParent S q)∈Finset.Icc ((rwParent S p).1-3) ((rwParent S p).1+3) ×ˢ
      Finset.Icc ((rwParent S p).2-3) ((rwParent S p).2+3):=by
  let ρ:ℝ:=(S:ℝ)*δ
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hp:rwCellCorner δ p∈rwCell ρ (rwParent S p):=rwCell_parent hδ hS p (rwCell_lower_mem hδ p)
  have hq:rwCellCorner δ q∈rwCell ρ (rwParent S q):=rwCell_parent hδ hS q (rwCell_lower_mem hδ q)
  have hx:|δ*p.1-δ*q.1| ≤ρ:=(le_max_left _ _).trans h
  have hy:|δ*p.2-δ*q.2| ≤ρ:=(le_max_right _ _).trans h
  have H (a b:ℤ)(u v:ℝ)(hu:u∈Ico (ρ*a) (ρ*((a:ℝ)+1)))
      (hv:v∈Ico (ρ*b) (ρ*((b:ℝ)+1)))(hClose:|u-v| ≤ρ):
      b∈Finset.Icc (a-3) (a+3):=by
    have H₁:|u-ρ*a| ≤ρ:=abs_le.mpr ⟨by linarith [hu.1,hρ],by linarith [hu.2]⟩
    have H₂:|v-ρ*b| ≤ρ:=abs_le.mpr ⟨by linarith [hv.1,hρ],by linarith [hv.2]⟩
    have he:ρ*((a:ℝ)-(b:ℝ))=(ρ*a-u)+(u-v)+(v-ρ*b):=by ring
    have hD:|ρ*((a:ℝ)-(b:ℝ))| ≤3*ρ:=by
      rw [he]
      have H₃:=abs_add_le (ρ*a-u) (u-v)
      rw [abs_sub_comm (ρ*a) u] at H₃
      have H₄:=abs_add_le ((ρ*a-u)+(u-v)) (v-ρ*b)
      linarith only [H₁,H₂,hClose,H₃,H₄]
    rw [abs_mul,abs_of_pos hρ] at hD
    have hAB:|(a:ℝ)-(b:ℝ)| ≤3:=le_of_mul_le_mul_left (by simpa only [mul_comm ρ] using hD) hρ
    obtain ⟨hA,hB⟩:=abs_le.mp hAB
    have hA':(b:ℝ)≤(a:ℝ)+3:=by linarith
    have hB':(a:ℝ)-3≤(b:ℝ):=by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hB',by exact_mod_cast hA'⟩
  exact Finset.mem_product.mpr ⟨H _ _ _ _ hp.1 hq.1 hx,H _ _ _ _ hp.2 hq.2 hy⟩

theorem rwWeighted_parent_ball {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(p:ℤ×ℤ)(K:ℝ)
    (hMass:∀q,rwWeightedParentMass P v S q≤K*((S:ℝ)*δ)*rwWeightTotal P v):
    (∑q∈P.filter (fun q=>rwCornerDistance δ p q≤(S:ℝ)*δ),v q)≤
      49*K*((S:ℝ)*δ)*rwWeightTotal P v:=by
  let V:=P.filter (fun q=>rwCornerDistance δ p q≤(S:ℝ)*δ)
  let B:=Finset.Icc ((rwParent S p).1-3) ((rwParent S p).1+3) ×ˢ
      Finset.Icc ((rwParent S p).2-3) ((rwParent S p).2+3)
  have hMap:∀q∈V,rwParent S q∈B:=fun q hq=>rwParent_coordinate_near hδ hS (Finset.mem_filter.mp hq).2
  have hB:B.card=49:=by
    unfold B
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
    rw [show (rwParent S p).1+3+1-((rwParent S p).1-3)=7 by ring,
      show (rwParent S p).2+3+1-((rwParent S p).2-3)=7 by ring]
    norm_num
  change (∑q∈V,v q)≤_
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _≤∑q∈B,rwWeightedParentMass P v S q:=by
      apply Finset.sum_le_sum
      intro q hq
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        (fun x hx _=>hv x (Finset.mem_filter.mp hx).1)
    _≤∑q∈B,K*((S:ℝ)*δ)*rwWeightTotal P v:=Finset.sum_le_sum (fun q _=>hMass q)
    _=_:=by simp [hB,nsmul_eq_mul];ring

end
end R532
