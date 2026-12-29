module
public import R532.ActualDiagonalEntropyScale
public import Mathlib.Data.Int.Interval

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

abbrev LargeDiagonalIndex:=ℕ×ℤ

def largeDiagonalCell (K:ℕ)(α:ℝ)(a:LargeDiagonalIndex):Set ℝ:=
  diagonalDyadicCell K (diagonalSpatialDepth α a.1) a.2

def largeDiagonalAnc (K:ℕ)(α:ℝ)(a b:LargeDiagonalIndex):Prop:=
  a.1 ≤ b.1 ∧ largeDiagonalCell K α b⊆largeDiagonalCell K α a

theorem largeDiagonalDepth_mono {α:ℝ}(hα1:α < 1):
    Monotone (diagonalSpatialDepth α):=by
  intro i j hij
  unfold diagonalSpatialDepth
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by linarith)

theorem largeDiagonalDepth_growth {α:ℝ}(hα1:α < 1){i j:ℕ}(hij:i ≤ j):
    (((diagonalSpatialDepth α j-diagonalSpatialDepth α i):ℕ):ℝ) ≤ (1-α)*((j:ℝ)-i)+1:=by
  have hD:=largeDiagonalDepth_mono hα1 hij
  rw [Nat.cast_sub hD]
  have h1:=Nat.floor_le (show 0 ≤ (1-α)*(j:ℝ) by positivity)
  have h2:=Nat.lt_floor_add_one ((1-α)*(i:ℝ))
  change (diagonalSpatialDepth α j:ℝ) ≤ (1-α)*(j:ℝ) at h1
  change (1-α)*(i:ℝ) < (diagonalSpatialDepth α i:ℝ)+1 at h2
  nlinarith

theorem largeDiagonalCell_measurable (K:ℕ)(α:ℝ)(a:LargeDiagonalIndex):
    MeasurableSet (largeDiagonalCell K α a):=diagonalDyadicCell_measurable _ _ _

theorem largeDiagonalCell_ancestor_of_meet {K:ℕ}{α:ℝ}(hα1:α < 1)
    {a b:LargeDiagonalIndex}(hab:a.1 ≤ b.1)
    (hMeet:(largeDiagonalCell K α a∩largeDiagonalCell K α b).Nonempty):
    largeDiagonalAnc K α a b:=by
  obtain ⟨x,hxA,hxB⟩:=hMeet
  let m:=diagonalSpatialDepth α a.1
  let n:=diagonalSpatialDepth α b.1
  have hm: m ≤ n:=largeDiagonalDepth_mono hα1 hab
  let d:=n-m
  have he:m+d=n:=Nat.add_sub_of_le hm
  have hxL:diagonalDyadicLabel m x=a.2:=hxA.2
  have hxR:diagonalDyadicLabel n x=b.2:=hxB.2
  have hP:b.2/(2:ℤ)^d=a.2:=by
    have H:=diagonalDyadicLabel_parent m d x
    rwa [he,hxL,hxR] at H
  refine ⟨hab,?_⟩
  intro y hy
  have hyR:diagonalDyadicLabel n y=b.2:=hy.2
  refine ⟨hy.1,?_⟩
  change diagonalDyadicLabel m y=a.2
  have H:=diagonalDyadicLabel_parent m d y
  rw [he,hyR,hP] at H
  exact H.symm

theorem largeDiagonalCell_same_depth_disjoint (K:ℕ)(α:ℝ){a b:LargeDiagonalIndex}
    (he:a.1=b.1)(hne:a ≠ b):Disjoint (largeDiagonalCell K α a) (largeDiagonalCell K α b):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ha:diagonalDyadicLabel (diagonalSpatialDepth α a.1) x=a.2:=hx.2
  have hb:diagonalDyadicLabel (diagonalSpatialDepth α b.1) x=b.2:=hy.2
  rw [he,hb] at ha
  exact hne (Prod.ext he ha.symm)

theorem largeDiagonalAnc_trans {K:ℕ}{α:ℝ}{a b c:LargeDiagonalIndex}
    (hab:largeDiagonalAnc K α a b)(hbc:largeDiagonalAnc K α b c):
    largeDiagonalAnc K α a c:=⟨hab.1.trans hbc.1,hbc.2.trans hab.2⟩

theorem largeDiagonalAnc_refl (K:ℕ)(α:ℝ)(a:LargeDiagonalIndex):largeDiagonalAnc K α a a:=⟨le_rfl,Subset.rfl⟩

def largeDiagonalFirst (K:ℕ)(α:ℝ)(F:Finset LargeDiagonalIndex):Finset LargeDiagonalIndex:=
  F.filter (fun a=>∀b∈F,b.1 < a.1 → ¬largeDiagonalAnc K α b a)

theorem largeDiagonalFirst_subset (K:ℕ)(α:ℝ)(F:Finset LargeDiagonalIndex):
    largeDiagonalFirst K α F⊆F:=Finset.filter_subset _ _

theorem largeDiagonalFirst_ancestor (K:ℕ)(α:ℝ)(F:Finset LargeDiagonalIndex){b:LargeDiagonalIndex}(hb:b∈F):
    ∃a∈largeDiagonalFirst K α F,largeDiagonalAnc K α a b:=by
  let S:=F.filter (fun a=>largeDiagonalAnc K α a b)
  have hS:S.Nonempty:=⟨b,Finset.mem_filter.mpr ⟨hb,largeDiagonalAnc_refl K α b⟩⟩
  let m:=(S.image Prod.fst).min' (hS.image _)
  have hm:m∈S.image Prod.fst:=(S.image Prod.fst).min'_mem _
  obtain ⟨a,ha,hma⟩:=Finset.mem_image.mp hm
  have hF:a∈F:=(Finset.mem_filter.mp ha).1
  have hAnc:largeDiagonalAnc K α a b:=(Finset.mem_filter.mp ha).2
  refine ⟨a,Finset.mem_filter.mpr ⟨hF,?_⟩,hAnc⟩
  intro c hc hlt hcAnc
  have hS':c∈S:=Finset.mem_filter.mpr ⟨hc,largeDiagonalAnc_trans hcAnc hAnc⟩
  have H:m ≤ c.1:=(S.image Prod.fst).min'_le _ (Finset.mem_image.mpr ⟨c,hS',rfl⟩)
  omega

theorem largeDiagonalFirst_disjoint {K:ℕ}{α:ℝ}(hα1:α < 1)(F:Finset LargeDiagonalIndex):
    ((largeDiagonalFirst K α F:Finset LargeDiagonalIndex):Set LargeDiagonalIndex).PairwiseDisjoint (largeDiagonalCell K α):=by
  intro a ha b hb hne
  have haF:a∈F:=largeDiagonalFirst_subset K α F ha
  have hbF:b∈F:=largeDiagonalFirst_subset K α F hb
  rcases lt_trichotomy a.1 b.1 with hab|he|hba
  · apply Set.disjoint_left.mpr
    intro x hxa hxb
    have H:largeDiagonalAnc K α a b:=largeDiagonalCell_ancestor_of_meet hα1 hab.le ⟨x,hxa,hxb⟩
    exact (Finset.mem_filter.mp hb).2 a haF hab H
  · exact largeDiagonalCell_same_depth_disjoint K α he hne
  · apply Set.disjoint_left.mpr
    intro x hxa hxb
    have H:largeDiagonalAnc K α b a:=largeDiagonalCell_ancestor_of_meet hα1 hba.le ⟨x,hxb,hxa⟩
    exact (Finset.mem_filter.mp ha).2 b hbF hba H

def largeDiagonalDescendants (K:ℕ)(α:ℝ)(F:Finset LargeDiagonalIndex)(a:LargeDiagonalIndex)(j:ℕ):Finset LargeDiagonalIndex:=
  F.filter (fun b=>b.1=j ∧ largeDiagonalAnc K α a b)

theorem largeDiagonalDescendants_card {K:ℕ}{α:ℝ}(hα1:α < 1)
    (F:Finset LargeDiagonalIndex)(hF:∀b∈F,(largeDiagonalCell K α b).Nonempty)
    (a:LargeDiagonalIndex){j:ℕ}(haj:a.1 ≤ j):
    (largeDiagonalDescendants K α F a j).card ≤ 2^(diagonalSpatialDepth α j-diagonalSpatialDepth α a.1):=by
  let m:=diagonalSpatialDepth α a.1
  let n:=diagonalSpatialDepth α j
  let d:=n-m
  have hm:m ≤ n:=largeDiagonalDepth_mono hα1 haj
  have he:m+d=n:=Nat.add_sub_of_le hm
  let v:ℤ:=2^d
  have hv:0 < v:=by unfold v;positivity
  let I:=Finset.Ico (a.2*v) ((a.2+1)*v)
  have H:(largeDiagonalDescendants K α F a j).card ≤ I.card:=by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro b hb
      change b∈largeDiagonalDescendants K α F a j at hb
      obtain ⟨hFb,hj,hAnc⟩:=Finset.mem_filter.mp hb
      obtain ⟨x,hx⟩:=hF b hFb
      have hxA:=hAnc.2 hx
      have hL:diagonalDyadicLabel m x=a.2:=hxA.2
      have hR:diagonalDyadicLabel (diagonalSpatialDepth α b.1) x=b.2:=hx.2
      rw [hj] at hR
      have hDiv:=diagonalDyadicLabel_parent m d x
      rw [he,hL,hR] at hDiv
      change b.2/v=a.2 at hDiv
      have hM:=Int.emod_add_ediv_mul b.2 v
      rw [hDiv] at hM
      have hM0:=Int.emod_nonneg b.2 hv.ne'
      have hMv:=Int.emod_lt_of_pos b.2 hv
      apply Finset.mem_Ico.mpr
      constructor <;> nlinarith
    · intro b hb c hc heq
      have hb':b∈largeDiagonalDescendants K α F a j:=hb
      have hc':c∈largeDiagonalDescendants K α F a j:=hc
      exact Prod.ext ((Finset.mem_filter.mp hb').2.1.trans (Finset.mem_filter.mp hc').2.1.symm) heq
  have hI:(I.card:ℤ)=v:=by
    unfold I
    have hle:a.2*v≤(a.2+1)*v:=by nlinarith
    rw [Int.card_Ico_of_le (a:=a.2*v) (b:=(a.2+1)*v) hle]
    ring
  have hI':I.card=2^d:=by unfold v at hI;exact_mod_cast hI
  simpa only [hI',d,m,n] using H

end
end R532
