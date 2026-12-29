module
public import R532.ActualRWMaxBall

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwMaxRatio (δ s P r:ℝ):ℝ:= r^(2-2*s)*δ^s*P

theorem rwMaxRatio_identity {δ s P r:ℝ}(hδ:0<δ)(hr:0< r):
    rwMaxRatio δ s P r*(r/δ)^s= r^(2-s)*P:= by
  unfold rwMaxRatio
  rw [Real.div_rpow hr.le hδ.le]
  calc
    _=(r^(2-2*s)*r^s)*P*(δ^s/δ^s):= by ring
    _= _:= by rw [div_self (Real.rpow_pos_of_pos hδ _).ne',mul_one,←Real.rpow_add hr,show 2-2*s+s=2-s by ring]

theorem rwMaxRatio_mono {δ s P:ℝ}(hδ:0<δ)(hs:s≤1)(hP:0≤ P):
    MonotoneOn (rwMaxRatio δ s P) (Ici 0):= by
  intro r hr u hu hru
  unfold rwMaxRatio
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hru (by linarith)) (Real.rpow_nonneg hδ.le _)) hP

/-- Actual transition scale for the two max growth regimes, using only
a finite selection of original dyadic widths and the upper cardinal
bound at the fine endpoint. -/
theorem rwMaxRatio_choose (N:ℕ){s t A P:ℝ}(hs0:0≤ s)(hs1:s≤1)(hst:t≤2-s)(hP:0≤ P)(hA:1≤ A)
    (hMass:P≤ A*(rwScale 2 N)^(-t)):
    ∃m≤ N,
      (∀r:ℝ,rwScale 2 m< r→ r≤1→1≤ rwMaxRatio (rwScale 2 N) s P r)∧
      (∀r:ℝ,rwScale 2 N≤ r→ r≤ rwScale 2 m→ rwMaxRatio (rwScale 2 N) s P r≤4*A):= by
  let δ:= rwScale 2 N
  let F:= rwMaxRatio δ s P
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hMono:= rwMaxRatio_mono hδ hs1 hP
  have hSmall: F δ≤ A:= by
    unfold F rwMaxRatio
    calc
      _≤δ^(2-2*s)*δ^s*(A*δ^(-t)):= mul_le_mul_of_nonneg_left hMass (by positivity)
      _= A*δ^((2-2*s)+s+-t):= by rw [Real.rpow_add hδ,Real.rpow_add hδ];ring
      _≤ A:= by
        have H:δ^((2-2*s)+s+-t)≤1:= Real.rpow_le_one hδ.le hδ1 (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left H (zero_le_one.trans hA)
  let J:=(Finset.range (N+1)).filter (fun j=>1≤ F (rwScale 2 j))
  by_cases hJ:J.Nonempty
  · let m:= J.max' hJ
    obtain ⟨hm,hFd⟩:= Finset.mem_filter.mp (Finset.max'_mem J hJ)
    have hmN:m≤ N:= by have H:= Finset.mem_range.mp hm;omega
    refine ⟨m,hmN,?_,?_⟩
    · intro r hr hr1
      exact hFd.trans (hMono (rwScale_pos (by norm_num) m).le ((rwScale_pos (by norm_num) m).le.trans hr.le) hr.le)
    · intro r hr hr'
      have HH:= hMono (hδ.le.trans hr) (rwScale_pos (by norm_num) m).le hr'
      refine HH.trans ?_
      by_cases he:m= N
      · rw [he]
        exact hSmall.trans (by linarith)
      · have hNext:F (rwScale 2 (m+1))<1:= by
          apply lt_of_not_ge
          intro h
          have hMem:m+1∈J:= Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
          have H:= Finset.le_max' J _ hMem
          change m+1≤ m at H
          omega
        have hFac:(2:ℝ)^(2-2*s)≤4:= by
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show 2-2*s≤(2:ℝ) by linarith)).trans_eq
            (by norm_num [Real.rpow_two])
        have hEq:F (rwScale 2 m)=(2:ℝ)^(2-2*s)*F (rwScale 2 (m+1)):= by
          unfold F rwMaxRatio
          rw [←rwScale_succ (show 0<2 by norm_num) m,Real.mul_rpow (by norm_num) (rwScale_pos (by norm_num) _).le]
          ring
        change F (rwScale 2 m)≤4*A
        rw [hEq]
        have H:= mul_le_mul hFac hNext.le (by unfold F rwMaxRatio;exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (rwScale_pos (by norm_num) _).le _) (Real.rpow_nonneg hδ.le _)) hP) (by norm_num : (0:ℝ)≤4)
        exact H.trans (by linarith)
  · refine ⟨0,by omega,?_,?_⟩
    · intro r hr hr1
      rw [rwScale_zero] at hr
      linarith
    · intro r hr hr'
      have hF:F 1<1:= by
        apply lt_of_not_ge
        intro h
        have h0:0∈J:= Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [rwScale_zero]⟩
        exact hJ ⟨0,h0⟩
      rw [rwScale_zero] at hr'
      exact (hMono (hδ.le.trans hr) (by norm_num) hr').trans (hF.le.trans (by linarith))

/-- Max ball growth converts to the two literal physical regimes with
uniform fixed constants, rather than assuming their transition
geometry. -/
theorem rwActual_max_split (N:ℕ){s t A K:ℝ}(hs0:0≤ s)(hs1:s≤1)(hst:t≤2-s)(hA:1≤ A)(hK:1≤ K)
    (P:Finset (ℤ×ℤ))(hMass:(P.card:ℝ)≤ A*(rwScale 2 N)^(-t))
    (hBall:∀z:ℂ,∀r:ℝ,rwScale 2 N≤ r→ r≤1→
      ((rwMeetingCells P (rwScale 2 N) r z).card:ℝ)≤ K*max (r^(2-s)*P.card) ((r/rwScale 2 N)^s)):
    ∃m≤ N,rwLargeBallGrowth P (rwScale 2 N) (rwScale 2 m) (2-s) (4*A*K)∧
      rwLocalKatzTaoCount P (rwScale 2 N) (rwScale 2 m) s (4*A*K):= by
  let δ:= rwScale 2 N
  have hδ:= rwScale_pos (by norm_num : 0<2) N
  obtain ⟨m,hm,hHi,hLo⟩:= rwMaxRatio_choose N hs0 hs1 hst (Nat.cast_nonneg P.card) hA hMass
  have hD:= rwScale_pos (by norm_num : 0<2) m
  have hDδ:δ≤ rwScale 2 m:= rwScale_decreasing hm
  have hD1:rwScale 2 m≤1:= rwScale_le_one (by norm_num) m
  have h4:1≤4*A:= by linarith
  refine ⟨m,hm,?_,?_⟩
  · apply rwLargeBallGrowth_close hD (show 1≤4*A*K from one_le_mul_of_one_le_of_one_le h4 hK) P
    intro z r hr hr1
    have hr0:0< r:= hD.trans hr
    have H:= hHi r hr hr1.le
    have hRatio:= rwMaxRatio_identity (s:= s) (P:=(P.card:ℝ)) hδ hr0
    have hLe:(r/δ)^s≤ r^(2-s)*P.card:= by
      have HH:= mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hr0.le hδ.le) s)
      rw [one_mul,hRatio] at HH
      exact HH
    have Hball:= hBall z r (hDδ.trans hr.le) hr1.le
    rw [max_eq_left hLe] at Hball
    exact Hball.trans (by
      have hKK:K≤4*A*K:= by simpa only [one_mul] using mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hK)
      exact (mul_le_mul_of_nonneg_right hKK (mul_nonneg (Real.rpow_nonneg hr0.le (2-s)) (Nat.cast_nonneg P.card))).trans_eq (by ring))
  · intro z r hr hr'
    have hr0:= hδ.trans_le hr
    have hRatio:= rwMaxRatio_identity (s:= s) (P:=(P.card:ℝ)) hδ hr0
    have H:= hLo r hr hr'
    have hLe:r^(2-s)*P.card≤4*A*(r/δ)^s:= by rw [←hRatio];exact mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (div_nonneg hr0.le hδ.le) s)
    have hLe':(r/δ)^s≤4*A*(r/δ)^s:= by simpa only [one_mul] using mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (div_nonneg hr0.le hδ.le) s)
    exact (hBall z r hr (hr'.trans hD1)).trans ((mul_le_mul_of_nonneg_left (max_le hLe hLe') (zero_le_one.trans hK)).trans_eq (by ring))

end
end R532
