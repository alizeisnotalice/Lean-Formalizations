module
public import R532.ActualRWADRegular

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Keep the point and dual-tube density constants separate in the
actual shell pair-energy argument. This stronger form is needed
when a relative low-dimensional point density is converted to an
absolute density, without squaring the cardinal normalization. -/
theorem rwShell_energy_bound_separate (n:ℕ){s Kp Kt M:ℝ}(hs0:0 ≤ s)(hs1:s ≤ 1)(hKp:0≤Kp)(hKt:1≤Kt)(hM:0≤M)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident (rwScale 2 n) x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hPG:rwKatzTaoCount P (rwScale 2 n) s Kp)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) (rwScale 2 n) s Kt)
    (hRow:∀p∈P,((rwTubeRow R p).card:ℝ)≤M)
    {p:ℤ×ℤ}(hp:p∈P)(k:ℕ):
    (∑q∈P.filter (fun q=>rwShellIndex (rwScale 2 n) p q=k),
      (((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ))≤600*Kp*Kt*M:=by
  let δ:=rwScale 2 n
  have hδ:0<δ:=rwScale_pos (by norm_num) _
  let r:=rwShellRadius δ k
  have hr:0<r:=rwShell_radius_pos hδ _
  let V:=P.filter (fun q=>rwShellIndex δ p q=k)
  have hSub:V⊆P.filter (fun q=>rwCornerDistance δ p q≤r):=by
    intro q hq
    obtain ⟨hqP,hqK⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqP,by
      have H:rwCornerDistance δ p q≤rwShellRadius δ (rwShellIndex δ p q):=
        (rwShell_index_bound n (hP p hp) (hP q hqP)).2.1
      rw [hqK] at H
      exact H⟩
  have hCount:(V.card:ℝ)≤Kp*(3*r/δ)^s:=
    (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤_).trans
      (rwKatzTao_corner_ball hδ hPG p (rwShell_radius_le hδ k))
  have hK0:0≤Kt:=zero_le_one.trans hKt
  change (∑q∈V,(((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ))≤_
  cases k with
  |zero=>
    have hR:r=16*δ:=by simp [r,rwShellRadius]
    rw [hR,show 3*(16*δ)/δ=48 by field_simp [hδ.ne'] <;> ring] at hCount
    have h48:(48:ℝ)^s≤48:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤48) hs1
    have hCount':(V.card:ℝ)≤48*Kp:=hCount.trans ((mul_le_mul_of_nonneg_left h48 hKp).trans_eq (mul_comm _ _))
    calc
      _≤∑q∈V,M:=Finset.sum_le_sum (fun q hq=>
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : (_:ℝ)≤_).trans (hRow p hp))
      _=(V.card:ℝ)*M:=by simp [nsmul_eq_mul]
      _≤48*Kp*M:=mul_le_mul_of_nonneg_right hCount' hM
      _≤600*Kp*Kt*M:=by
        have HH:=mul_le_mul_of_nonneg_left hKt hKp
        have H₂:=mul_le_mul_of_nonneg_right HH hM
        nlinarith only [H₂,show 0≤Kp*Kt*M by positivity]
  |succ k=>
    have hrPrev:rwShellRadius δ k=r/2:=by
      dsimp[r,rwShellRadius]
      rw [pow_succ]
      ring
    have hFar:∀q∈V,r/2<rwCornerDistance δ p q:=by
      intro q hq
      obtain ⟨hqP,hqK⟩:=Finset.mem_filter.mp hq
      rw [←hrPrev]
      exact (rwShell_index_bound n (hP p hp) (hP q hqP)).2.2 k hqK
    have hNear:16*δ≤r/2:=by
      rw [←hrPrev]
      unfold rwShellRadius
      have H:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left H (show 0≤16*δ by positivity)]
    have hOne(q:ℤ×ℤ)(hq:q∈V):
        (((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ)≤100*Kt*(2*δ/r)^s*M:=by
      have hw:=hFar q hq
      have hw0:0<rwCornerDistance δ p q:=(by positivity : 0<r/2).trans hw
      have H:=rwCommonTube_count hδ hs0 hs1 hKt hP hInc hT hTG hp (Finset.mem_filter.mp hq).1
        (hNear.trans hw.le)
      have hFrac:δ/rwCornerDistance δ p q≤2*δ/r:=by
        apply (div_le_div_iff₀ hw0 hr).2
        nlinarith only [mul_le_mul_of_nonneg_left hw.le hδ.le]
      exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hδ.le hw0.le) hFrac hs0) (by positivity))
        (hRow p hp) (Nat.cast_nonneg _) (by positivity))
    have hFac:0≤100*Kt*(2*δ/r)^s*M:=by positivity
    have h6:(6:ℝ)^s≤6:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤6) hs1
    calc
      _≤∑q∈V,100*Kt*(2*δ/r)^s*M:=Finset.sum_le_sum hOne
      _=(V.card:ℝ)*(100*Kt*(2*δ/r)^s*M):=by simp [nsmul_eq_mul]
      _≤(Kp*(3*r/δ)^s)*(100*Kt*(2*δ/r)^s*M):=mul_le_mul_of_nonneg_right hCount hFac
      _=100*Kp*Kt*((3*r/δ)^s*(2*δ/r)^s)*M:=by ring
      _=100*Kp*Kt*6^s*M:=by
        rw [←Real.mul_rpow (by positivity : 0≤3*r/δ) (by positivity : 0≤2*δ/r),
          show 3*r/δ*(2*δ/r)=6 by field_simp [hδ.ne',hr.ne'] <;> ring]
      _≤600*Kp*Kt*M:=by
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) hM).trans_eq (by ring)

theorem rw_actual_pair_energy_separate (n:ℕ){s Kp Kt M:ℝ}(hs0:0 ≤ s)(hs1:s ≤ 1)(hKp:0≤Kp)(hKt:1≤Kt)(hM:0≤M)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident (rwScale 2 n) x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hPG:rwKatzTaoCount P (rwScale 2 n) s Kp)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) (rwScale 2 n) s Kt)
    (hRow:∀p∈P,((rwTubeRow R p).card:ℝ)≤M):
    (∑p∈P,∑q∈P,(((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ))≤
      600*Kp*Kt*M*(n+1)*P.card:=by
  have hLocal(p:ℤ×ℤ)(hp:p∈P):
      (∑q∈P,(((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ))≤600*Kp*Kt*M*(n+1):=by
    have hf:∀q∈P,rwShellIndex (rwScale 2 n) p q∈Finset.range (n+1):=fun q hq=>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (rwShell_index_bound n (hP p hp) (hP q hq)).1)
    rw [←Finset.sum_fiberwise_of_maps_to hf]
    exact (Finset.sum_le_sum (fun k _=>rwShell_energy_bound_separate n hs0 hs1 hKp hKt hM P R hP hInc hT hPG hTG hRow hp k)).trans_eq
      (by simp [nsmul_eq_mul,mul_comm,mul_left_comm])
  exact (Finset.sum_le_sum hLocal).trans_eq (by simp [nsmul_eq_mul,mul_comm])


end
end R532
