module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

abbrev Plane := ℝ×ℝ
abbrev GridIndex := ℤ×ℤ

/-- Literal translated half-open square, and the full integer grid of
translated squares of a fixed positive side. -/
def halfOpenSquare (o:Plane) (s:ℝ):Set Plane :=
  Ico o.1 (o.1+s) ×ˢ Ico o.2 (o.2+s)
def closedSquare (o:Plane) (s:ℝ):Set Plane :=
  Icc o.1 (o.1+s) ×ˢ Icc o.2 (o.2+s)
def gridOrigin (o:Plane) (w:ℝ) (i:GridIndex):Plane :=
  (o.1+(i.1:ℝ)*w,o.2+(i.2:ℝ)*w)
def gridSquare (o:Plane) (w:ℝ) (i:GridIndex):Set Plane:=
  halfOpenSquare (gridOrigin o w i) w
def axisKey (a w x:ℝ):ℤ:=⌊(x-a)/w⌋
def gridKey (o:Plane) (w:ℝ) (z:Plane):GridIndex:=
  (axisKey o.1 w z.1,axisKey o.2 w z.2)
def gridSquareAt (o:Plane) (w:ℝ) (z:Plane):Set Plane :=
  gridSquare o w (gridKey o w z)

theorem halfOpenSquare_measurable (o:Plane) (s:ℝ):MeasurableSet (halfOpenSquare o s) :=
  MeasurableSet.prod measurableSet_Ico measurableSet_Ico

theorem closedSquare_measurable (o:Plane) (s:ℝ):MeasurableSet (closedSquare o s) :=
  MeasurableSet.prod measurableSet_Icc measurableSet_Icc

theorem gridSquare_measurable (o:Plane) (w:ℝ) (i:GridIndex):MeasurableSet (gridSquare o w i) :=
  halfOpenSquare_measurable _ _

theorem axisKey_eq_iff {w:ℝ}(hw:0<w)(a x:ℝ)(i:ℤ):
    axisKey a w x=i ↔ x∈Ico (a+(i:ℝ)*w) (a+(i:ℝ)*w+w):=by
  rw [axisKey,Int.floor_eq_iff]
  change ((i:ℝ)≤(x-a)/w ∧ (x-a)/w<(i:ℝ)+1) ↔
    (a+(i:ℝ)*w≤x ∧ x<a+(i:ℝ)*w+w)
  rw [le_div_iff₀ hw,div_lt_iff₀ hw]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem gridKey_eq_iff (o:Plane) {w:ℝ}(hw:0<w)(z:Plane)(i:GridIndex):
    gridKey o w z=i ↔ z∈gridSquare o w i := by
  rcases i with ⟨i,j⟩
  rw [gridKey,Prod.mk.injEq,axisKey_eq_iff hw,axisKey_eq_iff hw]
  rfl

theorem mem_gridSquareAt (o:Plane) {w:ℝ}(hw:0<w)(z:Plane):
    z∈gridSquareAt o w z :=
  (gridKey_eq_iff o hw z _).mp rfl

theorem gridSquare_disjoint (o:Plane){w:ℝ}(hw:0<w){i j:GridIndex}(h:i≠j):
    Disjoint (gridSquare o w i) (gridSquare o w j) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  exact h (((gridKey_eq_iff o hw z i).mpr hz).symm.trans ((gridKey_eq_iff o hw z j).mpr hz'))

theorem gridKey_measurable (o:Plane){w:ℝ}(hw:0<w):
    Measurable (gridKey o w) := by
  intro s hs
  have h:(gridKey o w)⁻¹' s=⋃i:s,gridSquare o w i.val:=by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨⟨gridKey o w z,hz⟩,mem_gridSquareAt o hw z⟩
    · intro hz
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
      have H: gridKey o w z=i.val:=(gridKey_eq_iff o hw z i.val).mpr hi
      change gridKey o w z∈s
      rw [H];exact i.property
  rw [h]
  exact MeasurableSet.iUnion (fun i=>gridSquare_measurable _ _ _)

theorem gridSquareAt_eq_of_mem (o:Plane){w:ℝ}(hw:0<w){z:Plane}{i:GridIndex}
    (hz:z∈gridSquare o w i): gridSquareAt o w z=gridSquare o w i := by
  unfold gridSquareAt
  rw [(gridKey_eq_iff o hw z i).mpr hz]

theorem axisKey_mono (a:ℝ){w:ℝ}(hw:0<w):Monotone (axisKey a w) := by
  intro x y h
  unfold axisKey
  exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw.le)

theorem axisKey_near (a x y:ℝ){w:ℝ}(hw:0<w)(hxy:x≤y)(hyw:y≤x+w):
    axisKey a w x≤axisKey a w y ∧ axisKey a w y≤axisKey a w x+1 := by
  refine ⟨axisKey_mono a hw hxy,?_⟩
  have hx: (x-a)/w < (axisKey a w x:ℝ)+1:=Int.lt_floor_add_one _
  have hy: (axisKey a w y:ℝ)≤(y-a)/w:=Int.floor_le _
  have he: (y-a)/w≤(x-a)/w+1:=by
    have h:=div_le_div_of_nonneg_right (show y-a≤x+w-a by linarith) hw.le
    convert h using 1
    field_simp [hw.ne'] <;> ring
  have H:(axisKey a w y:ℝ)<(axisKey a w x:ℝ)+2:=by linarith
  have H':axisKey a w y<axisKey a w x+2:=by exact_mod_cast H
  omega

def squareGridCover (o:Plane) (w:ℝ) (c:Plane):Finset GridIndex :=
  ({axisKey o.1 w c.1,axisKey o.1 w c.1+1}:Finset ℤ) ×ˢ
  ({axisKey o.2 w c.2,axisKey o.2 w c.2+1}:Finset ℤ)

theorem squareGridCover_card (o:Plane) (w:ℝ) (c:Plane):
    (squareGridCover o w c).card≤4 := by
  unfold squareGridCover
  simp only [Finset.card_product]
  have h1:({axisKey o.1 w c.1,axisKey o.1 w c.1+1}:Finset ℤ).card≤2:=
    Finset.card_insert_le _ _ |>.trans (by simp)
  have h2:({axisKey o.2 w c.2,axisKey o.2 w c.2+1}:Finset ℤ).card≤2:=
    Finset.card_insert_le _ _ |>.trans (by simp)
  exact Nat.mul_le_mul h1 h2

theorem closedSquare_grid_cover (o:Plane){w l:ℝ}(hw:0<w)(hl:l≤w)(c:Plane):
    closedSquare c l⊆⋃i∈squareGridCover o w c,gridSquare o w i := by
  intro z hz
  have h1:=axisKey_near o.1 c.1 z.1 hw hz.1.1 (by linarith [hz.1.2])
  have h2:=axisKey_near o.2 c.2 z.2 hw hz.2.1 (by linarith [hz.2.2])
  have hm:gridKey o w z∈squareGridCover o w c:=by
    simp only [squareGridCover,gridKey,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨by omega,by omega⟩
  exact Set.mem_iUnion₂.mpr ⟨gridKey o w z,hm,mem_gridSquareAt o hw z⟩

theorem gridKey_inside_square (o:Plane){s:ℝ}(hs:0<s){A:ℕ}(hA:0<A)
    {z:Plane}(hz:z∈halfOpenSquare o s):
    0≤(gridKey o (s/A) z).1 ∧ (gridKey o (s/A) z).1<(A:ℤ) ∧
    0≤(gridKey o (s/A) z).2 ∧ (gridKey o (s/A) z).2<(A:ℤ):=by
  have hA':0<(A:ℝ):=by exact_mod_cast hA
  have hw:0<s/(A:ℝ):=div_pos hs hA'
  have h (a x:ℝ)(hx:x∈Ico a (a+s)):0≤axisKey a (s/A) x ∧ axisKey a (s/A) x<(A:ℤ):=by
    have hL:0≤(x-a)/(s/(A:ℝ)):=div_nonneg (sub_nonneg.mpr hx.1) hw.le
    have hU:(x-a)/(s/(A:ℝ))<(A:ℝ):=by
      rw [div_lt_iff₀ hw,show (A:ℝ)*(s/(A:ℝ))=s by field_simp [hA'.ne']]
      linarith [hx.2]
    unfold axisKey
    constructor
    · exact Int.floor_nonneg.mpr hL
    · have H:((⌊(x-a)/(s/(A:ℝ))⌋:ℤ):ℝ)<(A:ℝ):=(Int.floor_le _).trans_lt hU
      exact_mod_cast H
  exact ⟨(h o.1 z.1 hz.1).1,(h o.1 z.1 hz.1).2,(h o.2 z.2 hz.2).1,(h o.2 z.2 hz.2).2⟩

def gridCellMass (μ:Measure Plane) (E:Set Plane) (o:Plane)(w:ℝ)(z:Plane):ℝ :=
  μ.real (E∩gridSquareAt o w z)

theorem gridCellMass_measurable (μ:Measure Plane) (E:Set Plane) (o:Plane){w:ℝ}(hw:0<w):
    Measurable (gridCellMass μ E o w) :=
  (measurable_of_countable (fun i:GridIndex=>μ.real (E∩gridSquare o w i))).comp (gridKey_measurable o hw)

end R532.CFJLZSelection
