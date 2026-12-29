module
public import R532.ActualRWSemiWellCoarsen

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwSemiMass_zero_of_not_mem {N d:ℕ}(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(r:ℤ×ℤ)
    (hr:r∉rwSemiParents N d P):rwSemiMass N d P v r=0:=by
  unfold rwSemiMass rwWeightedParentMass
  have H:P.filter (fun p=>rwParent (2^(N-d)) p=r)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hr (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
  rw [H,Finset.sum_empty]

theorem RWSemiWellPoints.uniformUpper_all {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hA:0≤A){j:ℕ}(hj:j≤E.L)(r:ℤ×ℤ):
    rwSemiMass N (E.d j) D.P D.v r≤A*rwWeightTotal D.P D.v/(rwSemiParents N (E.d j) D.P).card:=by
  by_cases hr:r∈rwSemiParents N (E.d j) D.P
  · exact D.uniformUpper j hj r hr
  · rw [rwSemiMass_zero_of_not_mem D.P D.v r hr]
    have hW:=D.total_pos
    positivity

theorem rwScale_two_ratio {d e H:ℕ}(hde:d≤e)(hH:e≤d+H):
    rwScale 2 d≤(2:ℝ)^H*rwScale 2 e:=by
  rw [←rwScale_two_coarse_factor hde]
  have H':(2:ℝ)^(e-d)≤(2:ℝ)^H:=pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  exact mul_le_mul_of_nonneg_right H' (rwScale_pos (by norm_num) e).le

theorem RWSemiWellPoints.rich_tube_nonempty_count {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A){b:ℝ}(hb:0<b){t:ℤ×ℤ}
    (hR:(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).Nonempty)
    {d:ℕ}(hd:d≤M):0<rwSemiTubeCount N d D.P t:=by
  obtain ⟨r,hr⟩:=hR
  have hrM: b≤ rwFourCoarseMass D.P D.v (rwScale 2 N) (2^(N-M)) t r:=(Finset.mem_filter.mp hr).2
  let F:=D.P.filter (fun p=>rwParent (2^(N-M)) p=r∧rwFourIncidence (rwScale 2 N) p t)
  have hF:F.Nonempty:=by
    by_contra hh
    change b≤∑p∈F,D.v p at hrM
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hrM
    exact (not_le_of_gt hb) hrM
  obtain ⟨p,hp⟩:=hF
  obtain ⟨hpP,hpr,hpt⟩:=Finset.mem_filter.mp hp
  have hScale:((2^(N-d):ℕ):ℝ)*rwScale 2 N=rwScale 2 d:=rwScale_two_coarse_factor (hd.trans D.fine)
  have H:=rwFour_parent_six (rwScale_pos (by norm_num) N) (show 0<2^(N-d) by positivity) hpt
  rw [hScale] at H
  exact Finset.card_pos.mpr ⟨rwParent (2^(N-d)) p,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,H⟩⟩

theorem RWSemiWellPoints.rich_level_lower_count {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A){b:ℝ}(hb:0<b){t:ℤ×ℤ}
    (hT:D.goodTube t)(hR:(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).Nonempty)
    {j:ℕ}(hj:j≤E.L)(hj0:1≤j):
    1≤(2:ℝ)^H*rwScale 2 (E.d j)*(rwSemiParents N (E.d j) D.P).card:=by
  have H:=D.rich_tube_nonempty_count hb hR (E.level_le hj)
  exact (by exact_mod_cast (show 1≤ rwSemiTubeCount N (E.d j) D.P t from H) : (1:ℝ)≤_).trans (hT.2 j hj hj0)

theorem RWSemiWellPoints.rich_weak_density {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hA:1≤A){b:ℝ}(hb:0<b){t:ℤ×ℤ}
    (hT:D.goodTube t)(hR:(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).Nonempty)
    {d:ℕ}(hd:d≤M)(r:ℤ×ℤ):
    rwSemiMass N d D.P D.v r≤A*(2:ℝ)^(2*H)*rwScale 2 d*rwWeightTotal D.P D.v:=by
  obtain ⟨j,hj,hjL,hjR⟩:=E.level_cover hd
  have hM:=D.total_pos
  have hD:=rwScale_two_ratio hjL (hjR.trans (E.step j hj))
  have hRef:=rwSemiMass_refine hjL (hd.trans D.fine) D.P D.v D.nonnegative r
  let r':=rwParent (2^(d-E.d j)) r
  by_cases h0:j=0
  · have hD':(1:ℝ)≤(2:ℝ)^H*rwScale 2 d:=by simpa only [h0,E.d_zero,rwScale_zero] using hD
    have hM':rwSemiMass N d D.P D.v r≤ rwWeightTotal D.P D.v:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _=>D.nonnegative p hp)
    have hK:1≤A*(2:ℝ)^H:=one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
    have hK':1≤A*(2:ℝ)^(2*H)*rwScale 2 d:=by
      rw [two_mul,pow_add]
      have H:=one_le_mul_of_one_le_of_one_le hK hD'
      nlinarith only [H]
    exact hM'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK' hM.le)
  · have hC:=D.rich_level_lower_count hb hT hR (show j≤E.L by omega) (show 1≤j by omega)
    have hN:0<((rwSemiParents N (E.d j) D.P).card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (D.parents_nonempty _)
    have hMass:=D.uniformUpper_all (zero_le_one.trans hA) (show j≤E.L by omega) r'
    have hDiv: A*rwWeightTotal D.P D.v/(rwSemiParents N (E.d j) D.P).card≤
      A*rwWeightTotal D.P D.v*((2:ℝ)^H*rwScale 2 (E.d j)):=by
      apply (div_le_iff₀ hN).2
      have H:=mul_le_mul_of_nonneg_left hC (show 0≤A*rwWeightTotal D.P D.v by positivity)
      nlinarith only [H]
    apply hRef.trans (hMass.trans (hDiv.trans _))
    rw [two_mul,pow_add]
    have H':=mul_le_mul_of_nonneg_left hD (show 0≤A*rwWeightTotal D.P D.v*(2:ℝ)^H by positivity)
    nlinarith only [H']

theorem RWSemiWellPoints.rich_count_upper {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A){b:ℝ}(hb:0<b){t:ℤ×ℤ}
    (hT:D.goodTube t):
    ((rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card:ℝ)≤
      (2:ℝ)^H*rwScale 2 M*(rwSemiParents N M D.P).card:=by
  let R:=rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t
  let T:=(rwSemiParents N M D.P).filter (fun q=>rwClosedSixIncidence (rwScale 2 M) (rwScale 2 M) q (rwParent (2^(N-M)) t))
  have hRT:R⊆T:=by
    intro r hr
    obtain ⟨hrP,hrM⟩:=Finset.mem_filter.mp hr
    let F:=D.P.filter (fun p=>rwParent (2^(N-M)) p=r∧rwFourIncidence (rwScale 2 N) p t)
    have hF:F.Nonempty:=by
      by_contra hh
      change b≤∑p∈F,D.v p at hrM
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hrM
      exact (not_le_of_gt hb) hrM
    obtain ⟨p,hp⟩:=hF
    obtain ⟨hpP,hpr,hpt⟩:=Finset.mem_filter.mp hp
    have H:=rwFour_parent_six (rwScale_pos (by norm_num) N) (show 0<2^(N-M) by positivity) hpt
    rw [rwScale_two_coarse_factor D.fine,hpr] at H
    exact Finset.mem_filter.mpr ⟨hrP,H⟩
  have hC:(T.card:ℝ)≤(2:ℝ)^H*rwScale 2 M*(rwSemiParents N M D.P).card:=by
    have H:=hT.2 E.L le_rfl E.L_pos
    rwa [E.d_last] at H
  exact (by exact_mod_cast Finset.card_le_card hRT : (R.card:ℝ)≤(T.card:ℝ)).trans hC

end
end R532
