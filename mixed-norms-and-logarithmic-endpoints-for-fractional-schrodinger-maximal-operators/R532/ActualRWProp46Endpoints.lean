module
public import R532.ActualRWProp46Dyadic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwMeetingCells_mono_radius (P:Finset (ℤ×ℤ))(δ:ℝ){r₁ r₂:ℝ}(hr:r₁≤ r₂)(z:ℂ):
    rwMeetingCells P δ r₁ z⊆rwMeetingCells P δ r₂ z:= by
  intro p hp
  obtain ⟨hpP,x,hx,hB⟩:= Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpP,⟨x,hx,(mem_ball.mpr ((mem_ball.mp hB).trans_le hr))⟩⟩

theorem rwMeetingCells_right_limit (P:Finset (ℤ×ℤ))(δ:ℝ)(z:ℂ){r b:ℝ}(hrb:r< b)
    (g:ℝ→ℝ)(hg:ContinuousAt g r)(h:∀u∈Ioo r b,((rwMeetingCells P δ u z).card:ℝ)≤ g u):
    ((rwMeetingCells P δ r z).card:ℝ)≤ g r:= by
  by_contra! hh
  let c:ℝ:=(rwMeetingCells P δ r z).card
  have hGap:0< c-g r:= by dsimp[c];linarith
  obtain ⟨a,ha,hNear⟩:= Metric.continuousAt_iff.mp hg (c-g r) hGap
  let u:= r+min (a/2) ((b-r)/2)
  have hm:0< min (a/2) ((b-r)/2):= lt_min (by positivity) (by linarith)
  have hu₁:r< u:= by dsimp[u];linarith
  have hu₂:u< b:= by dsimp[u];have H:= min_le_right (a/2) ((b-r)/2);linarith
  have huDist:dist u r< a:= by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu₁.le)]
    dsimp[u];have H:= min_le_left (a/2) ((b-r)/2);linarith
  have hErr:= hNear huDist
  rw [Real.dist_eq] at hErr
  have hG:g u< c:= by linarith [(abs_lt.mp hErr).2]
  have hSub:((rwMeetingCells P δ r z).card:ℝ)≤(rwMeetingCells P δ u z).card:= by
    exact_mod_cast Finset.card_le_card (rwMeetingCells_mono_radius P δ hu₁.le z)
  exact (not_le_of_gt hG) (hSub.trans (h u ⟨hu₁,hu₂⟩))

/-- Because finitely many half-open cells meeting an open ball have
actual witness points strictly inside that ball, their count is
already attained at some strictly smaller radius. -/
theorem rwMeetingCells_stable_below (P:Finset (ℤ×ℤ))(δ:ℝ)(z:ℂ){r a:ℝ}(har:a< r):
    ∃u∈Ioo a r,rwMeetingCells P δ u z= rwMeetingCells P δ r z:= by
  let X:= rwMeetingCells P δ r z
  have hWitness:∀p∈X,∃x:ℂ,x∈rwComplexPoint '' rwCell δ p∧ dist x z< r:= by
    intro p hp
    obtain ⟨hpP,x,hx,hB⟩:= Finset.mem_filter.mp hp
    exact ⟨x,hx,hB⟩
  choose x hx using hWitness
  let d(p:ℤ×ℤ):ℝ:= if hp:p∈X then dist (x p hp) z else a
  by_cases hX:X.Nonempty
  · obtain ⟨p,hp,hm⟩:= Finset.exists_max_image X d hX
    have hd:d p< r:= by dsimp[d];rw [dif_pos hp];exact (hx p hp).2
    obtain ⟨u,hu,hur⟩:= exists_between (max_lt har hd)
    refine ⟨u,⟨(le_max_left _ _).trans_lt hu,hur⟩,Finset.Subset.antisymm (rwMeetingCells_mono_radius P δ hur.le z) ?_⟩
    intro q hq
    have hDist:d q< u:=(hm q hq).trans_lt ((le_max_right _ _).trans_lt hu)
    dsimp[d] at hDist
    rw [dif_pos hq] at hDist
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,⟨x q hq,(hx q hq).1,hDist⟩⟩
  · obtain ⟨u,hu,hur⟩:= exists_between har
    have hEmpty:X=∅:= Finset.not_nonempty_iff_eq_empty.mp hX
    refine ⟨u,⟨hu,hur⟩,Finset.Subset.antisymm (rwMeetingCells_mono_radius P δ hur.le z) ?_⟩
    rw [←show X= rwMeetingCells P δ r z from rfl,hEmpty]
    exact Finset.empty_subset _

theorem rwLargeBallGrowth_close {δ Δ t C:ℝ}(hΔ:0<Δ)(hC:1≤ C)
    (P:Finset (ℤ×ℤ))
    (h:∀z:ℂ,∀r:ℝ,Δ< r→ r<1→((rwMeetingCells P δ r z).card:ℝ)≤ C*r^t*P.card):
    rwLargeBallGrowth P δ Δ t C:= by
  intro z r hr hr1
  by_cases h1:r=1
  · rw [h1,Real.one_rpow,mul_one]
    exact (by exact_mod_cast Finset.card_filter_le (s:= P) (fun p=>(rwComplexPoint '' rwCell δ p∩Metric.ball z 1).Nonempty) : (_:ℝ)≤(P.card:ℝ)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg P.card))
  · have hr1':r<1:= lt_of_le_of_ne hr1 h1
    apply rwMeetingCells_right_limit P δ z hr1' (fun u=> C*u^t*P.card)
    · exact (continuousAt_const.mul (Real.continuousAt_rpow_const r t (Or.inl (hΔ.trans_le hr).ne'))).mul continuousAt_const
    · intro u hu
      exact h z u (hr.trans_lt hu.1) hu.2

theorem rwLocalKatzTao_close {δ Δ s K:ℝ}(hδ:0<δ)(hD:δ≤Δ)(hs:0≤ s)(hK:1≤ K)
    (P:Finset (ℤ×ℤ))
    (h:∀z:ℂ,∀r:ℝ,δ< r→ r<Δ→((rwMeetingCells P δ r z).card:ℝ)≤ K*(r/δ)^s):
    rwLocalKatzTaoCount P δ Δ s (25*K):= by
  intro z r hr hr'
  by_cases hEq:Δ=δ
  · have he:r=δ:= le_antisymm (hr'.trans_eq hEq) hr
    subst r
    have HH:= rwGridMeeting_card (r:=δ) hδ 1 (by simp) P z
    have H:(rwMeetingCells P δ δ z).card≤25:= by simpa using HH
    rw [div_self hδ.ne',Real.one_rpow,mul_one]
    have H':((rwMeetingCells P δ δ z).card:ℝ)≤25:= by exact_mod_cast H
    exact H'.trans (by nlinarith)
  · have hδD:δ<Δ:= lt_of_le_of_ne hD (Ne.symm hEq)
    have H:((rwMeetingCells P δ r z).card:ℝ)≤ K*(r/δ)^s:= by
      by_cases he:r=Δ
      · subst r
        obtain ⟨u,hu,hU⟩:= rwMeetingCells_stable_below P δ z hδD
        rw [←hU]
        exact (h z u hu.1 hu.2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (div_nonneg (hδ.le.trans hu.1.le) hδ.le) (div_le_div_of_nonneg_right hu.2.le hδ.le) hs) (zero_le_one.trans hK))
      · apply rwMeetingCells_right_limit P δ z (lt_of_le_of_ne hr' he) (fun u=> K*(u/δ)^s)
        · have hc:ContinuousAt (fun u:ℝ=> u/δ) r:= continuousAt_id.div_const _
          have hCpow:ContinuousAt (fun u:ℝ=>(u/δ)^s) r :=
            (Real.continuousAt_rpow_const (r/δ) s (Or.inl (div_pos (hδ.trans_le hr) hδ).ne')).comp (f:=fun u:ℝ=>u/δ) hc
          exact continuousAt_const.mul hCpow
        · intro u hu
          exact h z u (hr.trans_lt hu.1) hu.2
    exact H.trans (mul_le_mul_of_nonneg_right (show K≤25*K by linarith)
      (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hδ.le) s))

end
end R532
