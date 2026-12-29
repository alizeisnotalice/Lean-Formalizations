module
public import R532.ActualAnnularPhysicalLocalization
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section

namespace AnnularGraph
variable {E:Set ℝ}

def gridCell (G:AnnularGraph E)(s:ℝ)(i:ℤ×ℤ):Set ℝ:=
  {w|w∈E∧G.X w∈Ico ((i.1:ℝ)*s) ((i.1+1:ℤ)*s)∧
    G.T w∈Ico ((i.2:ℝ)*s) ((i.2+1:ℤ)*s)}

def gridColor (i:ℤ×ℤ):ℤ×ℤ:=(i.1%3,i.2%3)

theorem gridCell_measurable (G:AnnularGraph E)(hE:MeasurableSet E)(s:ℝ)(i:ℤ×ℤ):
    MeasurableSet (G.gridCell s i):=
  hE.inter ((G.hX measurableSet_Ico).inter (G.hT measurableSet_Ico))

theorem gridCell_cover (G:AnnularGraph E)(s:ℝ)(hs:0<s):
    (⋃i:ℤ×ℤ,G.gridCell s i)=E:=by
  ext w
  simp only[mem_iUnion,gridCell,mem_setOf_eq]
  constructor
  · rintro ⟨i,h,hX,hT⟩
    exact h
  · intro hw
    let i:ℤ×ℤ:=(⌊G.X w/s⌋,⌊G.T w/s⌋)
    refine ⟨i,hw,?_,?_⟩
    · change G.X w∈Ico (((⌊G.X w/s⌋:ℤ):ℝ)*s) ((((⌊G.X w/s⌋:ℤ)+1:ℤ):ℝ)*s)
      -- explicit membership without ambiguous precedence
      exact ⟨(le_div_iff₀ hs).mp (Int.floor_le _),(div_lt_iff₀ hs).mp (by exact_mod_cast Int.lt_floor_add_one (G.X w/s))⟩
    · change G.T w∈Ico (((⌊G.T w/s⌋:ℤ):ℝ)*s) ((((⌊G.T w/s⌋:ℤ)+1:ℤ):ℝ)*s)
      exact ⟨(le_div_iff₀ hs).mp (Int.floor_le _),(div_lt_iff₀ hs).mp (by exact_mod_cast Int.lt_floor_add_one (G.T w/s))⟩

theorem gridCell_coord_unique (s:ℝ)(hs:0<s)(x:ℝ)(i j:ℤ)
    (hi:x∈Ico ((i:ℝ)*s) ((i+1:ℤ)*s))
    (hj:x∈Ico ((j:ℝ)*s) ((j+1:ℤ)*s)):i=j:=by
  have h1:(i:ℝ)<((j+1:ℤ):ℝ):=lt_of_mul_lt_mul_right (hi.1.trans_lt hj.2) hs.le
  have h2:(j:ℝ)<((i+1:ℤ):ℝ):=lt_of_mul_lt_mul_right (hj.1.trans_lt hi.2) hs.le
  have H1:i < j+1:=by exact_mod_cast h1
  have H2:j < i+1:=by exact_mod_cast h2
  omega

theorem gridCell_disjoint (G:AnnularGraph E)(s:ℝ)(hs:0<s)(i j:ℤ×ℤ)(hij:i≠j):
    Disjoint (G.gridCell s i) (G.gridCell s j):=by
  apply Set.disjoint_left.mpr
  intro w hi hj
  have hx:=gridCell_coord_unique s hs _ i.1 j.1 hi.2.1 hj.2.1
  have ht:=gridCell_coord_unique s hs _ i.2 j.2 hi.2.2 hj.2.2
  exact hij (Prod.ext hx ht)

theorem gridColor_separated_coord (i j:ℤ×ℤ)(hij:i≠j)(hC:gridColor i=gridColor j):
    i.1+3≤ j.1 ∨ j.1+3≤ i.1 ∨ i.2+3≤ j.2 ∨ j.2+3≤ i.2:=by
  have h1:=congrArg Prod.fst hC
  have h2:=congrArg Prod.snd hC
  change i.1%3=j.1%3 at h1
  change i.2%3=j.2%3 at h2
  by_contra! H
  exact hij (Prod.ext (by omega) (by omega))

theorem gridColor_separated (G:AnnularGraph E)(s:ℝ)(hs:0<s)(i j:ℤ×ℤ)
    (hij:i≠j)(hC:gridColor i=gridColor j)(u v:ℝ)
    (hu:u∈G.gridCell s i)(hv:v∈G.gridCell s j):
    2*s≤G.distance u v:=by
  have H {i j:ℤ}{x y:ℝ}(hi:i+3≤j)(hx:x∈Ico ((i:ℝ)*s) ((i+1:ℤ)*s))
      (hy:y∈Ico ((j:ℝ)*s) ((j+1:ℤ)*s)):2*s≤|x-y|:=by
    have hIJ:(i:ℝ)+3≤j:=by exact_mod_cast hi
    have H1:=mul_le_mul_of_nonneg_right hIJ hs.le
    have H2:x<((i:ℝ)+1)*s:=by simpa using hx.2
    have H3:(j:ℝ)*s≤y:=hy.1
    have hXY:x≤y:=by nlinarith
    rw[abs_of_nonpos (sub_nonpos.mpr hXY)]
    nlinarith
  unfold distance
  rcases gridColor_separated_coord i j hij hC with h|h|h|h
  · linarith [H h hu.2.1 hv.2.1,abs_nonneg (G.T u-G.T v)]
  · linarith [show 2*s≤|G.X u-G.X v| by rw[abs_sub_comm];exact H h hv.2.1 hu.2.1,abs_nonneg (G.T u-G.T v)]
  · linarith [H h hu.2.2 hv.2.2,abs_nonneg (G.X u-G.X v)]
  · linarith [show 2*s≤|G.T u-G.T v| by rw[abs_sub_comm];exact H h hv.2.2 hu.2.2,abs_nonneg (G.X u-G.X v)]

end AnnularGraph
end
end R532
