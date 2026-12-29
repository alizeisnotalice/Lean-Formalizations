module
public import R532.ActualRWPairEnergySeparate

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwRelative_to_absolute_lower_dim {δ s t K:ℝ}(hδ:0<δ)(hδ1:δ≤1)(ht0:0≤ t)(hst:t≤ s)(hK:1≤ K)
    (P:Finset (ℤ×ℤ))(hP:rwBallDensity P δ t K):
    rwKatzTaoCount P δ s (K*δ^t*P.card):= by
  intro z r hr
  have hr0:0< r:= hδ.trans_le hr
  have hR:1≤ r/δ:=(le_div_iff₀ hδ).2 (by simpa using hr)
  have hPow:(r/δ)^t≤(r/δ)^s:= Real.rpow_le_rpow_of_exponent_le hR hst
  have he:δ^t*(r/δ)^t= r^t:= by
    rw [←Real.mul_rpow hδ.le (div_nonneg hr0.le hδ.le)]
    congr 1;field_simp [hδ.ne']
  by_cases hr1:r≤1
  · exact (hP z r hr hr1).trans (by
      have HH:= mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hδ.le t)
      rw [he] at HH
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HH (zero_le_one.trans hK)) (Nat.cast_nonneg _))).trans_eq (by ring))
  · have hr1':1< r:= lt_of_not_ge hr1
    have hRt:1≤ r^t:= Real.one_le_rpow hr1'.le ht0
    have hC:1≤K*δ^t*(r/δ)^s:=by
      rw [mul_assoc K]
      exact one_le_mul_of_one_le_of_one_le hK
        (hRt.trans (by rw [←he];exact mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hδ.le _)))
    have hCard:((rwMeetingCells P δ r z).card:ℝ)≤(P.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
    have H:(P.card:ℝ)≤K*δ^t*(r/δ)^s*P.card:=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg P.card)
    exact hCard.trans (H.trans_eq (by ring))

/-- Direct true proof of the low point-dimension extreme of RW
Theorem 4.1, without needing the cited earlier projection theorem.
The exact loss is 600 Kp Kt B log(1/delta), not an unspecified
conditional incidence estimate. -/
theorem rw_actual_low_dim (N:ℕ){s t Kp Kt:ℝ}(hs0:0≤ s)(hs1:s≤1)(ht0:0≤ t)(hst:t≤ s)(hKp:1≤ Kp)(hKt:1≤ Kt)
    (P:Finset (ℤ×ℤ))(hPne:P.Nonempty)
    (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(m B:ℕ)(hm:0< m)(hB:1≤ B)
    (hP:∀p∈P,rwCell (rwScale 2 N) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧ rwIncident (rwScale 2 N) x.1 x.2)
    (hT:∀u∈R.image Prod.snd,-1≤ rwScale 2 N*u.1∧ rwScale 2 N*((u.1:ℝ)+1)≤1)
    (hRow:∀p∈P,m≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)
    (hPG:rwBallDensity P (rwScale 2 N) t Kp)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) (rwScale 2 N) s Kt):
    (m:ℝ)/(600*Kp*Kt*B*(N+1)*(rwScale 2 N)^t)≤(R.image Prod.snd).card:= by
  let δ:= rwScale 2 N
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hPpos:0<(P.card:ℝ):= by exact_mod_cast Finset.card_pos.mpr hPne
  have hmpos:0<(m:ℝ):= by exact_mod_cast hm
  have hBpos:0<(B:ℝ):= by exact_mod_cast (show 1≤ B from hB)
  have hKp0:0< Kp:= zero_lt_one.trans_le hKp
  have hKt0:0< Kt:= zero_lt_one.trans_le hKt
  have hPG':rwKatzTaoCount P δ s (Kp*δ^t*P.card):= rwRelative_to_absolute_lower_dim hδ hδ1 ht0 hst hKp P hPG
  have hE:= rw_actual_pair_energy_separate N hs0 hs1 (show 0≤ Kp*δ^t*P.card by positivity) hKt
    (show 0≤(B:ℝ)*m by positivity) P R hP hInc hT hPG' hTG (fun p hp=> by exact_mod_cast (hRow p hp).2)
  rw [rwTupleEnergy_eq R P (fun x hx=>(hInc x hx).1)] at hE
  have hMap:(↑R:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:= fun x hx=>(hInc x hx).1
  have hR:P.card*m≤ R.card:= by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    calc
      _=∑p∈P,m:= by simp
      _≤ _:= Finset.sum_le_sum (fun p hp=> by rw [←rwTubeRow_card];exact (hRow p hp).1)
  have hR':(P.card:ℝ)*m≤ R.card:= by exact_mod_cast hR
  have hSum:(∑u∈R.image Prod.snd,(rwTubeDegree R u:ℝ))= R.card:= by
    rw [←Nat.cast_sum]
    exact_mod_cast (Finset.card_eq_sum_card_image Prod.snd R).symm
  have hCS:= sq_sum_le_card_mul_sum_sq (s:= R.image Prod.snd) (f:= fun u=>(rwTubeDegree R u:ℝ))
  rw [hSum] at hCS
  have H:((P.card:ℝ)*m)^2≤(R.image Prod.snd).card*(600*(Kp*δ^t*P.card)*Kt*((B:ℝ)*m)*(N+1)*P.card):=
    (pow_le_pow_left₀ (by positivity) hR' 2).trans (hCS.trans (by gcongr))
  apply (div_le_iff₀ (show 0<600*Kp*Kt*B*(N+1)*δ^t by positivity)).2
  apply le_of_mul_le_mul_left _ (show 0<(P.card:ℝ)^2*(m:ℝ) by positivity)
  exact (by ring : (P.card:ℝ)^2*(m:ℝ)*m=((P.card:ℝ)*m)^2).le.trans (H.trans_eq (by ring))

end
end R532
