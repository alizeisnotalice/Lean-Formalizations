module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.DivMod
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

abbrev DyadicInterval:=ℤ×ℤ

def dyadicWidth (I:DyadicInterval):ℝ:=(2:ℝ)^I.1

def dyadicLeft (I:DyadicInterval):ℝ:= (I.2:ℝ)*dyadicWidth I

def dyadicCell (I:DyadicInterval):Set ℝ:=Ico (dyadicLeft I) (dyadicLeft I+dyadicWidth I)

def dyadicCenter (I:DyadicInterval):ℝ:=dyadicLeft I+dyadicWidth I/2

def dyadicParent (I:DyadicInterval):DyadicInterval:=(I.1+1,I.2/2)

def dyadicAncestor (I:DyadicInterval):ℕ→DyadicInterval
  | 0=>I
  | n+1=>dyadicParent (dyadicAncestor I n)

theorem dyadicWidth_pos (I:DyadicInterval):0<dyadicWidth I:=zpow_pos (by norm_num) _

theorem dyadicCell_measurable (I:DyadicInterval):MeasurableSet (dyadicCell I):=measurableSet_Ico

theorem dyadicCell_volume (I:DyadicInterval):volume (dyadicCell I)=ENNReal.ofReal (dyadicWidth I):=by
  unfold dyadicCell;rw [Real.volume_Ico];congr 1;ring

theorem dyadicParent_width (I:DyadicInterval):dyadicWidth (dyadicParent I)=2*dyadicWidth I:=by
  unfold dyadicWidth dyadicParent
  dsimp only
  rw [zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one,mul_comm]

theorem dyadicParent_contains (I:DyadicInterval):dyadicCell I⊆dyadicCell (dyadicParent I):=by
  intro x hx
  have hW:=dyadicWidth_pos I
  have hidx : (2*(I.2/2):ℤ)≤I.2 ∧ I.2≤2*(I.2/2)+1:=by omega
  have h1:2*((I.2/2:ℤ):ℝ)≤(I.2:ℝ):=by exact_mod_cast hidx.1
  have h2:(I.2:ℝ)≤2*((I.2/2:ℤ):ℝ)+1:=by exact_mod_cast hidx.2
  have ha:=mul_le_mul_of_nonneg_right h1 hW.le
  have hb:=mul_le_mul_of_nonneg_right h2 hW.le
  unfold dyadicCell dyadicLeft at hx ⊢
  rw [dyadicParent_width]
  dsimp only [dyadicParent]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem dyadicAncestor_level (I:DyadicInterval)(n:ℕ):(dyadicAncestor I n).1=I.1+n:=by
  induction n with
  | zero=>simp [dyadicAncestor]
  | succ n ih=>rw [dyadicAncestor,dyadicParent,ih];push_cast;ring

theorem dyadicAncestor_width (I:DyadicInterval)(n:ℕ):dyadicWidth (dyadicAncestor I n)=2^n*dyadicWidth I:=by
  induction n with
  | zero=>simp [dyadicAncestor]
  | succ n ih=>rw [dyadicAncestor,dyadicParent_width,ih,pow_succ];ring

theorem dyadicAncestor_contains (I:DyadicInterval)(n:ℕ):dyadicCell I⊆dyadicCell (dyadicAncestor I n):=by
  induction n with
  | zero=>exact Subset.rfl
  | succ n ih=>exact ih.trans (dyadicParent_contains _)

theorem dyadicAncestor_add (I:DyadicInterval)(n m:ℕ):dyadicAncestor I (n+m)=dyadicAncestor (dyadicAncestor I n) m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>change dyadicParent (dyadicAncestor I (n+m))=dyadicParent (dyadicAncestor (dyadicAncestor I n) m);rw [ih]

theorem sameLevel_disjoint {I J:DyadicInterval}(h:I.1=J.1)(hne:I≠J):
    Disjoint (dyadicCell I) (dyadicCell J):=by
  have hW:dyadicWidth I=dyadicWidth J:=by unfold dyadicWidth;rw [h]
  have hneq:I.2≠J.2:=by intro hj;exact hne (Prod.ext h hj)
  rw [Set.disjoint_left]
  intro x hx hy
  unfold dyadicCell dyadicLeft at hx hy
  rw [←hW] at hy
  rcases lt_or_gt_of_ne hneq with hh|hh
  · have hIdx:(I.2:ℝ)+1≤(J.2:ℝ):=by exact_mod_cast (show I.2+1≤J.2 by omega)
    have H:=mul_le_mul_of_nonneg_right hIdx (dyadicWidth_pos I).le
    linarith [hx.2,hy.1]
  · have hIdx:(J.2:ℝ)+1≤(I.2:ℝ):=by exact_mod_cast (show J.2+1≤I.2 by omega)
    have H:=mul_le_mul_of_nonneg_right hIdx (dyadicWidth_pos I).le
    linarith [hy.2,hx.1]

theorem dyadic_overlap_ancestor {I J:DyadicInterval}(h:I.1≤J.1)
    (hx:∃x,x∈dyadicCell I∧x∈dyadicCell J):
    ∃n:ℕ,dyadicAncestor I n=J:=by
  let n:ℕ:=(J.1-I.1).toNat
  have hn:(n:ℤ)=J.1-I.1:=Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have hl:(dyadicAncestor I n).1=J.1:=by rw [dyadicAncestor_level,hn];ring
  refine ⟨n,?_⟩
  by_contra hneq
  obtain ⟨x,hx,hx'⟩:=hx
  exact Set.disjoint_left.mp (sameLevel_disjoint hl hneq) (dyadicAncestor_contains I n hx) hx'

theorem dyadicCell_diam {I:DyadicInterval}{x y:ℝ}(hx:x∈dyadicCell I)(hy:y∈dyadicCell I):
    |x-y|≤dyadicWidth I:=by
  unfold dyadicCell at hx hy
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

def dyadicAt (k:ℤ)(x:ℝ):DyadicInterval:=(k,⌊x/(2:ℝ)^k⌋)

theorem dyadicAt_contains (k:ℤ)(x:ℝ):x∈dyadicCell (dyadicAt k x):=by
  have hW:0<(2:ℝ)^k:=zpow_pos (by norm_num) _
  have H:=Int.floor_le (x/(2:ℝ)^k)
  have H':=Int.lt_floor_add_one (x/(2:ℝ)^k)
  unfold dyadicCell dyadicLeft dyadicWidth dyadicAt
  constructor
  · exact (le_div_iff₀ hW).mp H
  · have hh: x<((⌊x/(2:ℝ)^k⌋:ℤ):ℝ)*(2:ℝ)^k+(2:ℝ)^k:=by
      have :=(div_lt_iff₀ hW).mp H'
      linarith
    exact hh

end
end R532.OtherEdge
