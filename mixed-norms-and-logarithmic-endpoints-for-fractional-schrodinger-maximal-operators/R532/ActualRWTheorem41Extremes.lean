module
public import R532.ActualRWHighDimension

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Both extremes of original RW Theorem 4.1 with the original
min exponent and arbitrary positive epsilon. No claim is made here
for the intermediate range s< t<2-s. -/
theorem rw_actual_theorem41_extremes_lower (ε:ℝ)(hε:0<ε)(B:ℕ)(hB:1≤ B):
    ∃η c:ℝ,0<η∧0< c∧∀N:ℕ,∀s t:ℝ,0< s→ s≤1→0< t→ t≤2→(t≤ s∨2≤ s+t)→
      ∀P:Finset (ℤ×ℤ),P.Nonempty→∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,0< m→
      let δ:= rwScale 2 N
      let K:=δ^(-η)
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
      (∀u∈R.image Prod.snd,-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)→
      (∀p∈P,m≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
      rwBallDensity P δ t K→(∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
      c*δ^(-min t (min ((s+t)/2) 1)+ε)*(m:ℝ)≤(R.image Prod.snd).card:= by
  let η:= min (ε/100) (1/100:ℝ)
  have hη:0<η:= lt_min (by positivity) (by norm_num)
  have hηε:η≤ε/100:= min_le_left _ _
  have hη1:η≤1/100:= min_le_right _ _
  obtain ⟨C,hC,Hlog⟩:= rwDyadic_poly_uniform (η:=ε/2) (by positivity) (600*(B:ℝ)) (by positivity) 1
  obtain ⟨ch,hch,Hhigh⟩:= rw_actual_high_dim η hη B hB
  let c:= min (1/C) ch
  have hC0:0< C:= zero_lt_one.trans_le hC
  have hc:0< c:= lt_min (by positivity) hch
  refine ⟨η^2,c,by positivity,hc,?_⟩
  intro N s t hs hs1 ht ht2 hExtr P hP R m hm δ K hPu hInc hSlope hRow hPG hTG
  have hδ:0<δ:= rwScale_pos (by norm_num) N
  have hδ1:δ≤1:= rwScale_le_one (by norm_num) N
  have hK:1≤ K:= by dsimp[K];rw [←Real.rpow_zero δ];exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_nonpos.mpr (sq_nonneg _))
  have hηsq:η^2≤η/100:= by nlinarith only [mul_le_mul_of_nonneg_right hη1 hη.le]
  rcases hExtr with hlo|hhi
  · have hMin:min t (min ((s+t)/2) 1)= t:= min_eq_left (le_min (by linarith) (hlo.trans hs1))
    rw [hMin]
    have Hlow:= rw_actual_low_dim N hs.le hs1 ht.le hlo hK hK P hP R m B hm hB hPu hInc hSlope hRow hPG hTG
    have hPoly:600*(B:ℝ)*(N+1)≤ C*δ^(-ε/2):= by
      have HH:= Hlog N
      rw [show δ^(-ε/2)= (2:ℝ)^(ε/2*N) by rw [rwScale_rpow];congr 1;ring]
      exact (mul_le_mul_of_nonneg_left (show (N:ℝ)+1≤(N:ℝ)+3 by linarith) (by positivity)).trans
        (by simpa only [pow_one] using HH)
    have hDen:600*K*K*(B:ℝ)*(N+1)*δ^t≤ C*δ^(t-ε/2-2*η^2):= by
      calc
        _=(600*(B:ℝ)*(N+1))*(K*K*δ^t):= by ring
        _≤(C*δ^(-ε/2))*(K*K*δ^t):= mul_le_mul_of_nonneg_right hPoly (by positivity)
        _=C*(δ^(-ε/2)*δ^(-η^2)*δ^(-η^2)*δ^t):=by dsimp[K];ring
        _=_:=by rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 2;ring
    have hDen0:0<600*K*K*(B:ℝ)*(N+1)*δ^t:= by positivity
    have he:ε/2+2*η^2≤ε:= by nlinarith only [hηsq,hηε]
    refine (le_trans ?_ Hlow)
    apply (le_div_iff₀ hDen0).2
    calc
      _≤(1/C)*δ^(-t+ε/2+2*η^2)*(m:ℝ)*(C*δ^(t-ε/2-2*η^2)):= by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _)
          (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (Real.rpow_nonneg hδ.le _) (by positivity)) (Nat.cast_nonneg _))
          hDen (by positivity) (by positivity)
      _=(m:ℝ):= by
        rw [show (1/C)*δ^(-t+ε/2+2*η^2)*(m:ℝ)*(C*δ^(t-ε/2-2*η^2))=
          (1/C*C)*(m:ℝ)*(δ^(-t+ε/2+2*η^2)*δ^(t-ε/2-2*η^2)) by ring,
          div_mul_cancel₀ _ hC0.ne',←Real.rpow_add hδ,show -t+ε/2+2*η^2+(t-ε/2-2*η^2)=0 by ring,Real.rpow_zero,one_mul,mul_one]
  · have ht1:1≤ t:= by linarith
    have hMin:min t (min ((s+t)/2) 1)=1:= by rw [min_eq_right (by linarith : 1≤(s+t)/2),min_eq_right ht1]
    rw [hMin]
    have HH:= Hhigh N s t hs hs1 hhi ht2 P hP R m hm hPu hInc hSlope hRow hPG hTG
    have he:35*η+η^2≤ε:= by nlinarith only [hηsq,hηε]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (by linarith)) (Real.rpow_nonneg hδ.le _) hch.le) (Nat.cast_nonneg _)).trans HH

end
end R532
