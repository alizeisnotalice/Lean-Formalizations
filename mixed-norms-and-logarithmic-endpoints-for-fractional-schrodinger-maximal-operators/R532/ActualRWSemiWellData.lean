module
public import R532.ActualRWLowInductionAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- An actual coarse dyadic schedule from unit scale to the separated
scale. Repeated scales are permitted, so no divisibility assumption
on the exponent of the separated scale is necessary. -/
structure RWSemiWellSchedule (M H:ℕ) where
  L:ℕ
  L_pos:0<L
  d:ℕ→ℕ
  d_zero:d 0=0
  d_last:d L=M
  monotone:Monotone d
  step:∀j<L,d (j+1)≤d j+H

theorem RWSemiWellSchedule.level_le {M H:ℕ}(E:RWSemiWellSchedule M H){j:ℕ}(hj:j≤E.L):
    E.d j≤M:=(E.monotone hj).trans_eq E.d_last

theorem RWSemiWellSchedule.level_cover {M H:ℕ}(E:RWSemiWellSchedule M H){m:ℕ}(hm:m≤M):
    ∃j<E.L,E.d j ≤ m ∧ m ≤ E.d (j+1):=by
  have H:∃i≤E.L,m≤E.d i:=⟨E.L,le_rfl,by rwa [E.d_last]⟩
  let i:=Nat.find H
  have hI:i≤E.L ∧ m≤E.d i:=Nat.find_spec H
  by_cases hi:i=0
  · refine ⟨0,E.L_pos,?_,?_⟩
    · rw [E.d_zero];omega
    · have hM:m≤E.d 0:=by simpa only [hi] using hI.2
      exact hM.trans (E.monotone (by omega))
  · let j:=i-1
    have hJ:j+1=i:=by dsimp[j];omega
    refine ⟨j,by omega,?_,?_⟩
    · by_contra hn
      have hBad:¬(j≤E.L∧m≤E.d j):=Nat.find_min H (by omega)
      exact hBad ⟨by omega,le_of_lt (lt_of_not_ge hn)⟩
    · rw [hJ]
      exact hI.2

def rwSemiParents (N d:ℕ)(P:Finset (ℤ×ℤ)):Finset (ℤ×ℤ):=
  P.image (rwParent (2^(N-d)))

def rwSemiMass (N d:ℕ)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(q:ℤ×ℤ):ℝ:=
  rwWeightedParentMass P v (2^(N-d)) q

def rwSemiTubeCount (N d:ℕ)(P:Finset (ℤ×ℤ))(t:ℤ×ℤ):ℕ:=
  ((rwSemiParents N d P).filter (fun q=>rwClosedSixIncidence (rwScale 2 d) (rwScale 2 d) q
    (rwParent (2^(N-d)) t))).card

structure RWSemiWellPoints (M H N:ℕ)(E:RWSemiWellSchedule M H)(A:ℝ) where
  P:Finset (ℤ×ℤ)
  v:ℤ×ℤ→ℝ
  nonempty:P.Nonempty
  positive:∀p∈P,0<v p
  fine:M≤N
  box:∀p∈P,rwCell (rwScale 2 N) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1
  separated:rwCoarseSeparated P (rwScale 2 M) (2^(N-M))
  uniformUpper:∀j≤E.L,∀q∈rwSemiParents N (E.d j) P,
    rwSemiMass N (E.d j) P v q ≤ A*rwWeightTotal P v/(rwSemiParents N (E.d j) P).card
  uniformLower:∀j≤E.L,∀q∈rwSemiParents N (E.d j) P,
    rwWeightTotal P v/(A*(rwSemiParents N (E.d j) P).card)≤rwSemiMass N (E.d j) P v q

def RWSemiWellPoints.goodTube {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(t:ℤ×ℤ):Prop:=
  (-1≤rwScale 2 N*t.1 ∧ rwScale 2 N*((t.1:ℝ)+1)≤1)∧
    ∀j≤E.L,1≤j→(rwSemiTubeCount N (E.d j) D.P t:ℝ)≤
      (2:ℝ)^H*rwScale 2 (E.d j)*(rwSemiParents N (E.d j) D.P).card

theorem RWSemiWellPoints.nonnegative {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A):∀p∈D.P,0≤D.v p:=fun p hp=>(D.positive p hp).le

theorem RWSemiWellPoints.total_pos {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A):0<rwWeightTotal D.P D.v:=
  Finset.sum_pos D.positive D.nonempty

theorem RWSemiWellPoints.parents_nonempty {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(d:ℕ):(rwSemiParents N d D.P).Nonempty:=D.nonempty.image _

theorem rwSemiParents_compose {N d e:ℕ}(hde:d≤e)(he:e≤N)(P:Finset (ℤ×ℤ)):
    (rwSemiParents N e P).image (rwParent (2^(e-d)))=rwSemiParents N d P:=by
  unfold rwSemiParents
  rw [Finset.image_image]
  have hPow:(2^(N-e):ℕ)*2^(e-d)=2^(N-d):=by rw [←pow_add];congr 1;omega
  exact Finset.image_congr (fun p _=>by rw [Function.comp_apply,rwParent_compose (by positivity) (by positivity),hPow])

theorem rwSemiMass_refine {N d e:ℕ}(hde:d≤e)(he:e≤N)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p)(q:ℤ×ℤ):
    rwSemiMass N e P v q≤rwSemiMass N d P v (rwParent (2^(e-d)) q):=by
  unfold rwSemiMass rwWeightedParentMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp hp
    have heq:=congrArg (rwParent (2^(e-d))) hpq
    rw [rwParent_compose (by positivity) (by positivity)] at heq
    have hPow:(2^(N-e):ℕ)*2^(e-d)=2^(N-d):=by rw [←pow_add];congr 1;omega
    rw [hPow] at heq
    exact Finset.mem_filter.mpr ⟨hpP,heq⟩
  · intro p hp _;exact hv p (Finset.mem_filter.mp hp).1

theorem rwSemiParents_unit_bound {N d:ℕ}(hd:d≤N)(P:Finset (ℤ×ℤ))
    (hP:∀p∈P,rwCell (rwScale 2 N) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    ((rwSemiParents N d P).card:ℝ)≤(2:ℝ)^(2*d):=by
  have hScale:((2^(N-d):ℕ):ℝ)*rwScale 2 N=rwScale 2 d:=rwScale_two_coarse_factor hd
  have hR:rwScale 2 d*((2^d:ℕ):ℝ)=1:=rwScale_total_width (by norm_num : 1≤(2:ℕ)) d
  have hSub:rwSemiParents N d P⊆Finset.Ico (0:ℤ) ((2^d:ℕ):ℤ) ×ˢ Finset.Ico (0:ℤ) ((2^d:ℕ):ℤ):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    apply rwUnit_indices (rwScale_pos (by norm_num) d) hR
    have H:=rwCell_unit_parent (rwScale_pos (by norm_num) N)
      (show 0<2^(N-d) by positivity) (by rw [hScale,hR]) (hP q hq)
    rwa [hScale] at H
  have hC:=Finset.card_le_card hSub
  have hC':(rwSemiParents N d P).card≤(2:ℕ)^(2*d):=by
    rw [Finset.card_product,Int.card_Ico] at hC
    simp only [sub_zero,Int.toNat_natCast,←pow_add] at hC
    simpa only [two_mul] using hC
  exact_mod_cast hC'

theorem rwSemiParents_child_bound {N d e:ℕ}(hde:d≤e)(he:e≤N)(P:Finset (ℤ×ℤ)):
    ((rwSemiParents N e P).card:ℝ)≤(2:ℝ)^(2*(e-d))*(rwSemiParents N d P).card:=by
  have H:=rwParentImage_card (show 0<(2^(e-d):ℕ) by positivity) (rwSemiParents N e P)
  rw [rwSemiParents_compose hde he] at H
  rw [←pow_mul] at H
  have hC:((rwSemiParents N e P).card:ℝ)≤(2:ℝ)^((e-d)*2)*((rwSemiParents N d P).card:ℝ):=by exact_mod_cast H
  simpa only [mul_comm (e-d) 2] using hC

end
end R532
