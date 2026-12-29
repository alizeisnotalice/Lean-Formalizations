module
public import R532.ActualRWSemiWellData

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwSemiParents_push {N n d:ℕ}(hd:d≤n)(hn:n≤N)(P:Finset (ℤ×ℤ)):
    rwSemiParents n d (P.image (rwParent (2^(N-n))))=rwSemiParents N d P:=
  rwSemiParents_compose hd hn P

theorem rwSemiMass_push {N n d:ℕ}(hd:d≤n)(hn:n≤N)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(q:ℤ×ℤ):
    rwSemiMass n d (P.image (rwParent (2^(N-n)))) (rwWeightedParentMass P v (2^(N-n))) q=
      rwSemiMass N d P v q:=by
  unfold rwSemiMass
  rw [rwParentMass_compose (by positivity) (by positivity),←pow_add]
  congr 2;omega

theorem rwSemiTubeCount_push {N n d:ℕ}(hd:d≤n)(hn:n≤N)(P:Finset (ℤ×ℤ))(t:ℤ×ℤ):
    rwSemiTubeCount n d (P.image (rwParent (2^(N-n)))) (rwParent (2^(N-n)) t)=rwSemiTubeCount N d P t:=by
  unfold rwSemiTubeCount
  rw [rwSemiParents_push hd hn,rwParent_compose (by positivity) (by positivity),←pow_add]
  rw [show N-n+(n-d)=N-d by omega]

def RWSemiWellPoints.coarsen {M H N n:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hm:M≤n)(hn:n≤N):RWSemiWellPoints M H n E A where
  P:=D.P.image (rwParent (2^(N-n)))
  v:=rwWeightedParentMass D.P D.v (2^(N-n))
  nonempty:=D.nonempty.image _
  positive:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    apply Finset.sum_pos (fun r hr=>D.positive r (Finset.mem_filter.mp hr).1)
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
  fine:=hm
  box:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have hScale:((2^(N-n):ℕ):ℝ)*rwScale 2 N=rwScale 2 n:=rwScale_two_coarse_factor hn
    have H:=rwCell_unit_parent (rwScale_pos (by norm_num) N)
      (show 0<(2^(N-n):ℕ) by positivity) (by rw [hScale,rwScale_total_width (by norm_num : 1≤(2:ℕ)) n]) (D.box q hq)
    rwa [hScale] at H
  separated:=by
    have hPower:(2^(N-n):ℕ)*2^(n-M)=2^(N-M):=by rw [←pow_add];congr 1;omega
    exact rwCoarsened_spaced (δ:=rwScale 2 N) (show 0<(2^(N-n):ℕ) by positivity) (show 0<(2^(n-M):ℕ) by positivity)
      D.P (by rw [hPower];exact D.separated)
  uniformUpper:=by
    intro j hj q hq
    have hd: E.d j≤n:=(E.level_le hj).trans hm
    rw [rwSemiParents_push hd hn] at hq
    rw [rwSemiMass_push hd hn,rwSemiParents_push hd hn,rwWeightTotal,rwParentMass_total]
    exact D.uniformUpper j hj q hq
  uniformLower:=by
    intro j hj q hq
    have hd: E.d j≤n:=(E.level_le hj).trans hm
    rw [rwSemiParents_push hd hn] at hq
    rw [rwSemiMass_push hd hn,rwSemiParents_push hd hn,rwWeightTotal,rwParentMass_total]
    exact D.uniformLower j hj q hq

theorem RWSemiWellPoints.coarsen_total {M H N n:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hm:M≤n)(hn:n≤N):
    rwWeightTotal (D.coarsen hm hn).P (D.coarsen hm hn).v=rwWeightTotal D.P D.v:=by
  exact rwParentMass_total _ _ _

theorem RWSemiWellPoints.coarsen_good {M H N n:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hm:M≤n)(hn:n≤N)
    (t:ℤ×ℤ)(ht:D.goodTube t):(D.coarsen hm hn).goodTube (rwParent (2^(N-n)) t):=by
  constructor
  · have hScale:((2^(N-n):ℕ):ℝ)*rwScale 2 N=rwScale 2 n:=rwScale_two_coarse_factor hn
    have H:=rwSlope_parent (rwScale_pos (by norm_num) N) (show 0<(2^(N-n):ℕ) by positivity)
      (by rw [hScale,rwScale_total_width (by norm_num : 1≤(2:ℕ)) n]) ht.1
    rwa [hScale] at H
  · intro j hj hj0
    have hd:E.d j≤n:=(E.level_le hj).trans hm
    change (rwSemiTubeCount n (E.d j) (D.P.image (rwParent (2^(N-n)))) (rwParent (2^(N-n)) t):ℝ)≤
      (2:ℝ)^H*rwScale 2 (E.d j)*(rwSemiParents n (E.d j) (D.P.image (rwParent (2^(N-n))))).card
    rw [rwSemiTubeCount_push hd hn,rwSemiParents_push hd hn]
    exact ht.2 j hj hj0

theorem rwFour_parent_six {δ:ℝ}(hδ:0<δ){S:ℕ}(hS:0<S){p t:ℤ×ℤ}
    (h:rwFourIncidence δ p t):rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t):=by
  by_cases hs:S=1
  · subst S
    simp only [Nat.cast_one,one_mul,rwParent_one]
    exact h.trans (Metric.cthickening_mono (by linarith) _)
  · have hS':2≤(S:ℝ):=by exact_mod_cast (show 2≤S by omega)
    let ρ:ℝ:=(S:ℝ)*δ
    have hρ:0<ρ:=by dsimp[ρ];positivity
    have hp:=rwCell_lower_mem hδ p
    obtain ⟨z,hz,hDist⟩:=Metric.mem_thickening_iff.mp
      ((Metric.cthickening_subset_thickening' (show 0<5*δ by positivity)
        (show 4*δ<5*δ by linarith) (rwPhysicalTube δ t))
        (h (Set.mem_image_of_mem rwComplexPoint hp)))
    have hp':(δ*p.1,δ*p.2)∈rwCell ρ (rwParent S p):=rwCell_parent hδ hS p hp
    rintro x ⟨q,hq,rfl⟩
    have hNear:=rwCell_diameter hρ hq hp'
    have hI:rwComplexPoint q∈Metric.thickening (6*ρ) (rwPhysicalTube ρ (rwParent S t)):=by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨z,rwTube_parent hδ hS t hz,?_⟩
      have H:=dist_triangle (rwComplexPoint q) (rwComplexPoint (δ*p.1,δ*p.2)) z
      nlinarith only [H,hNear,hDist,hδ,show 2*δ≤ρ by nlinarith only [mul_le_mul_of_nonneg_right hS' hδ.le]]
    exact Metric.thickening_subset_cthickening _ _ hI

end
end R532
