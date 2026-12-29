module
public import R532.ActualABCLargePlunneckeDec

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 200000
set_option diagnostics false

theorem abc_grid_triple_upper (d:ℝ)(X U V:Finset ℝ) :
    spN d (X+U+V) ≤ 3*(((spGrid d X+spGrid d U)+spGrid d V).card:ℝ) := by
  let S := (spGrid d X+spGrid d U)+spGrid d V
  let F : Finset ℤ := ({0,1,2}:Finset ℤ)
  have hSub : spGrid d (X+U+V) ⊆ S+F := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,hw,y,hy,rfl⟩ := Finset.mem_add.mp hv
    obtain ⟨x,hx,u,hu,rfl⟩ := Finset.mem_add.mp hw
    have hs0 : spFloor d x+spFloor d u+spFloor d y∈S :=
      Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨_,Finset.mem_image_of_mem _ hx,_,Finset.mem_image_of_mem _ hu,rfl⟩,
        _,Finset.mem_image_of_mem _ hy,rfl⟩
    rcases spFloor_add d x u with h₁|h₁ <;> rcases spFloor_add d (x+u) y with h₂|h₂
    · exact Finset.mem_add.mpr ⟨_,hs0,0,by simp[F],by rw [h₂,h₁]; ring⟩
    · exact Finset.mem_add.mpr ⟨_,hs0,1,by simp[F],by rw [h₂,h₁]⟩
    · exact Finset.mem_add.mpr ⟨_,hs0,1,by simp[F],by rw [h₂,h₁]; ring⟩
    · exact Finset.mem_add.mpr ⟨_,hs0,2,by simp[F],by rw [h₂,h₁]; ring⟩
  have hc : (F.card:ℝ)=3 := by norm_num [F]
  have h := Finset.card_le_card hSub |>.trans (Finset.card_add_le (s:=S) (t:=F))
  have hh : ((spGrid d (X+U+V)).card:ℝ) ≤ (S.card:ℝ)*F.card := by exact_mod_cast h
  rw [hc,mul_comm] at hh
  exact hh

/-- Metric large-subset Plünnecke for two distinct dilated summands.
Actual original coordinates are retained; no balancing cardinalities. -/
theorem abc_metric_large_plunnecke (d:ℝ)(A U V:Finset ℝ)(hA:A.Nonempty)
    (hInj : Set.InjOn (spFloor d) (↑A : Set ℝ)) {K:ℝ}(hK:0≤K)
    (hU:spN d (A+U) ≤ K*A.card)(hV:spN d (A+V) ≤ K*A.card) :
    ∃X⊆A,(A.card:ℝ)/2≤X.card ∧ spN d (X+U+V)≤192*K^2*X.card := by
  let a := spGrid d A
  let b := spGrid d U ∪ spGrid d V
  have ha : a.card=A.card := Finset.card_image_of_injOn (s:=A) (f:=spFloor d) hInj
  have hane : a.Nonempty := hA.image _
  have hAB : ((a+b).card:ℝ) ≤ (4*K)*a.card := by
    have h := spGrid_add_lower d A U
    have h' := spGrid_add_lower d A V
    have hSum : ((a+b).card:ℝ) ≤ ((a+spGrid d U).card:ℝ)+((a+spGrid d V).card:ℝ) := by
      dsimp[b]; rw [Finset.add_union];exact_mod_cast Finset.card_union_le _ _
    rw [ha]
    change ((spGrid d A+spGrid d U).card:ℝ) ≤ 2*spN d (A+U) at h
    change ((spGrid d A+spGrid d V).card:ℝ) ≤ 2*spN d (A+V) at h'
    change ((a+spGrid d U).card:ℝ) ≤ 2*spN d (A+U) at h
    change ((a+spGrid d V).card:ℝ) ≤ 2*spN d (A+V) at h'
    linarith only [h,h',hU,hV,hSum]
  obtain ⟨x,hx,hxcard,hxBound⟩ := abc_large_plunnecke_dec (G:=ℤ) a b hane (by positivity : 0≤4*K) hAB
  let X := A.filter (fun p=>spFloor d p∈x)
  have hXsub : X⊆A := Finset.filter_subset _ _
  have hXlift : spGrid d X=x := spGrid_lift d A x hx
  have hXcard : X.card=x.card := by
    rw [←hXlift]
    symm
    change (X.image (spFloor d)).card=X.card
    exact Finset.card_image_of_injOn (s:=X) (f:=spFloor d) (hInj.mono (fun p hp => hXsub hp))
  refine ⟨X,hXsub,by rw [hXcard,←ha];exact hxcard,?_⟩
  have hSub : (spGrid d X+spGrid d U)+spGrid d V⊆x+b+b := by
    rw [hXlift]
    exact Finset.add_subset_add (Finset.add_subset_add Finset.Subset.rfl Finset.subset_union_left) Finset.subset_union_right
  have hC : (((spGrid d X+spGrid d U)+spGrid d V).card:ℝ)≤((x+b+b).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  have hh := abc_grid_triple_upper d X U V
  rw [hXcard]
  calc
    _ ≤ 3*((x+b+b).card:ℝ) := hh.trans (mul_le_mul_of_nonneg_left hC (by norm_num))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hxBound (show (0:ℝ)≤3 by norm_num)]

end
end R532
