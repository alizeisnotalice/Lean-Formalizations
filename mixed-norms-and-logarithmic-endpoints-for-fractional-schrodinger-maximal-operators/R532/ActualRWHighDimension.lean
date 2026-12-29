module
public import R532.ActualRWLowDimension
public import R532.ActualRWCor47Algebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwBallDensity_mass_lower {δ s C:ℝ}(hδ:0<δ)(hδ1:δ≤1)
    (P:Finset (ℤ×ℤ))(hP:P.Nonempty)(hG:rwBallDensity P δ s C):
    1≤ C*δ^s*P.card:= by
  obtain ⟨p,hp⟩:= hP
  let z:= rwComplexPoint (rwCellCorner δ p)
  have hpM:p∈rwMeetingCells P δ δ z:= Finset.mem_filter.mpr ⟨hp,⟨z,
    Set.mem_image_of_mem _ (rwCell_lower_mem hδ p),by simp [z,hδ]⟩⟩
  exact (by exact_mod_cast Finset.card_pos.mpr ⟨p,hpM⟩ : (1:ℝ)≤ _).trans (hG z δ le_rfl hδ1)

theorem rwHighDim_minimum {δ η s t P M B:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hs:s≤1)(hst:2≤ s+t)
    (hP:0≤ P)(hM:0≤ M)(hB:1≤ B)
    (hp:δ^(η^2-t)≤ P)(hm:(1/B)*δ^(η^2-s)≤ M):
    (1/B)*δ^(η^2-1)*M≤ rwProp46Minimum P M δ:= by
  have hB0:0< B:= zero_lt_one.trans_le hB
  have hBinv:1/B≤1:=(div_le_iff₀ hB0).2 (by simpa only [one_mul] using hB)
  have hBinv0:0≤1/B:= by positivity
  have ht:1≤ t:= by linarith
  unfold rwProp46Minimum
  apply le_min
  · have hExp:η^2-t≤η^2-1:= by linarith
    have hPow:= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hBinv hPow (Real.rpow_nonneg hδ.le _) zero_le_one).trans
      (by simpa only [one_mul] using hp)) hM
  · apply le_min
    · have hPs:δ^((η^2-t)/2)≤ Real.sqrt P:= by
        have H:= Real.sqrt_le_sqrt hp
        rwa [Real.sqrt_eq_rpow (δ^(η^2-t)),←Real.rpow_mul hδ.le,show (η^2-t)*(1/2)=(η^2-t)/2 by ring] at H
      have hMs:Real.sqrt (1/B)*δ^((η^2-s)/2)≤ Real.sqrt M:= by
        have H:= Real.sqrt_le_sqrt hm
        rwa [Real.sqrt_mul hBinv0,Real.sqrt_eq_rpow (δ^(η^2-s)),←Real.rpow_mul hδ.le,show (η^2-s)*(1/2)=(η^2-s)/2 by ring] at H
      have hBs:1/B≤ Real.sqrt (1/B):= Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right hBinv hBinv0])
      have hExp:η^2-(s+t)/2≤η^2-1:= by linarith
      calc
        _≤ Real.sqrt (1/B)*δ^(η^2-(s+t)/2)*M:= mul_le_mul_of_nonneg_right
          (mul_le_mul hBs (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (Real.rpow_nonneg hδ.le _) (Real.sqrt_nonneg _)) hM
        _=δ^((η^2-t)/2)*M*(Real.sqrt (1/B)*δ^((η^2-s)/2)):= by
          rw [show η^2-(s+t)/2=(η^2-t)/2+(η^2-s)/2 by ring,Real.rpow_add hδ];ring
        _≤ _:= mul_le_mul (mul_le_mul_of_nonneg_right hPs hM) hMs (by positivity) (by positivity)
    · have hPow:δ^(η^2-1)≤δ^(-1:ℝ):= Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith [sq_nonneg η])
      calc
        _≤1*δ^(-1:ℝ)*M:= mul_le_mul_of_nonneg_right
          (mul_le_mul hBinv hPow (Real.rpow_nonneg hδ.le _) zero_le_one) hM
        _= M/δ:= by rw [one_mul,Real.rpow_neg_one];ring

/-- Direct actual large point-dimension regime for the RW main theorem
using the full verified Prop4.6 at Delta= delta. -/
theorem rw_actual_high_dim (η:ℝ)(hη:0<η)(B:ℕ)(hB:1≤ B):
    ∃c:ℝ,0< c∧∀N:ℕ,∀s t:ℝ,0< s→ s≤1→2≤ s+t→ t≤2→
      ∀P:Finset (ℤ×ℤ),P.Nonempty→∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,0< m→
      let δ:= rwScale 2 N
      let K:=δ^(-η^2)
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
      (∀u∈R.image Prod.snd,-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)→
      (∀p∈P,m≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
      rwBallDensity P δ t K→(∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
      c*δ^(35*η+η^2-1)*(m:ℝ)≤(R.image Prod.snd).card:= by
  obtain ⟨c,hc,H⟩:= rw_actual_prop46_original_lower_degree η hη B hB
  have hBR:1≤(B:ℝ):= by exact_mod_cast hB
  have hB0:0<(B:ℝ):= zero_lt_one.trans_le hBR
  refine ⟨c/B,by positivity,?_⟩
  intro N s t hs hs1 hst ht P hP R m hm δ K hPu hInc hSlope hRow hPG hTG
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hK:1≤ K:= by dsimp[K];rw [←Real.rpow_zero δ];exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr (sq_nonneg _))
  have hPG':∀z:ℂ,∀r:ℝ,δ< r→ r<1→((rwMeetingCells P δ r z).card:ℝ)≤ K*r^(2-s)*P.card:= by
    intro z r hr hr'
    exact (hPG z r hr.le hr'.le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans hr) hr'.le (by linarith)) (zero_le_one.trans hK)) (Nat.cast_nonneg _))
  have HH:= H N N le_rfl s hs hs1 P hP R m hm hPu hInc hSlope hRow hTG hPG' (fun z r hr hr'=> False.elim (not_lt_of_gt hr hr'))
  have hPmass:1≤ K*δ^t*P.card:= rwBallDensity_mass_lower hδ hδ1 P hP hPG
  have hPmass':δ^(η^2-t)≤(P.card:ℝ):= by
    simpa only [one_div,inv_one,one_mul] using rwCor47_rowmass hδ (zero_le_one.trans hK) (Nat.cast_nonneg P.card) (by norm_num : (0:ℝ)<1) (show K≤1*δ^(-η^2) by simp [K]) hPmass
  obtain ⟨p,hp⟩:= hP
  have hRowne:(rwTubeRow R p).Nonempty:= Finset.card_pos.mp (hm.trans_le (hRow p hp).1)
  have hRowmass:1≤ K*δ^s*(rwTubeRow R p).card:= rwBallDensity_mass_lower hδ hδ1 _ hRowne (hTG p hp)
  have hRowmass':1≤(B:ℝ)*K*δ^s*m:= hRowmass.trans ((mul_le_mul_of_nonneg_left (show ((rwTubeRow R p).card:ℝ)≤(B:ℝ)*m by exact_mod_cast (hRow p hp).2)
    (mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hδ.le _))).trans_eq (by ring))
  have hMmass:= rwCor47_rowmass hδ (show 0≤(B:ℝ)*K by positivity) (Nat.cast_nonneg m) hB0 (show (B:ℝ)*K≤(B:ℝ)*δ^(-η^2) by rfl) hRowmass'
  have hMin:= rwHighDim_minimum hδ hδ1 hs1 hst (Nat.cast_nonneg P.card) (Nat.cast_nonneg m) hBR hPmass' hMmass
  calc
    _= c*δ^(35*η)*((1/B)*δ^(η^2-1)*(m:ℝ)):= by rw [show 35*η+η^2-1=35*η+(η^2-1) by ring,Real.rpow_add hδ];ring
    _≤ c*δ^(35*η)*rwProp46Minimum P.card m δ:= mul_le_mul_of_nonneg_left hMin (by positivity)
    _≤ _:= HH

end
end R532
