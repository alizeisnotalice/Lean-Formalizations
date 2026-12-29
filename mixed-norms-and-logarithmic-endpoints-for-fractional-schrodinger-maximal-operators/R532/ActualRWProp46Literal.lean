module
public import R532.ActualRWProp46Original

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwProp46Minimum_comparable {P M m δ B:ℝ}(hP:0≤ P)(hM:0≤ M)(hm:0≤ m)
    (hδ:0<δ)(hB:1≤ B)(hMM:M≤ B*m):
    rwProp46Minimum P M δ≤ B^2*rwProp46Minimum P m δ:= by
  have hB0:0≤ B:= zero_le_one.trans hB
  have hB2:B≤ B^2:= by nlinarith only [mul_le_mul_of_nonneg_right hB hB0]
  have hM₂:M≤ B^2*m:= hMM.trans (mul_le_mul_of_nonneg_right hB2 hm)
  have hS:Real.sqrt M≤ B*Real.sqrt m:= by
    exact (Real.sqrt_le_sqrt hM₂).trans_eq (by rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB0])
  unfold rwProp46Minimum
  rw [mul_min_of_nonneg _ _ (sq_nonneg B),mul_min_of_nonneg _ _ (sq_nonneg B)]
  apply le_min
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hM₂ hP).trans_eq (by ring))
  · apply le_min
    · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
      have H:= mul_le_mul hMM hS (Real.sqrt_nonneg M) (mul_nonneg hB0 hm)
      have H':Real.sqrt P*M*Real.sqrt M≤Real.sqrt P*(B*m*(B*Real.sqrt m)):=by
        convert mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg P) using 1 <;> ring
      exact H'.trans_eq (by ring)
    · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
      exact (div_le_div_of_nonneg_right hM₂ hδ.le).trans_eq (by ring)

/-- Ren–Wang Proposition 4.6, all original epsilons, dyadic scales,
all true original relative ball and two-interval spacing conditions,
original integer M with both-sided comparable incident degree.
The finite assigned relation is a subset of the actual physical tube
intersections and its tube image is itself no larger than the
original family. No external incidence estimate remains assumed. -/
theorem rw_actual_prop46 (ε:ℝ)(hε:0<ε)(B:ℕ)(hB:1≤ B):
    ∃c:ℝ,0< c∧∀N M:ℕ,M≤ N→∀s:ℝ,0< s→ s≤1→∀P:Finset (ℤ×ℤ),
      ∀R:Finset ((ℤ×ℤ)×(ℤ×ℤ)),∀m:ℕ,
      let δ:= rwScale 2 N
      let Δ:= rwScale 2 M
      let K:=δ^(-ε^2)
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)→
      (∀t∈R.image Prod.snd,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      (∀p∈P,(m:ℝ)/B≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B*m)→
      (∀p∈P,rwBallDensity (rwTubeRow R p) δ s K)→
      (∀z:ℂ,∀r:ℝ,Δ< r→ r<1→((rwMeetingCells P δ r z).card:ℝ)≤ K*r^(2-s)*P.card)→
      (∀z:ℂ,∀r:ℝ,δ< r→ r<Δ→((rwMeetingCells P δ r z).card:ℝ)≤ K*(r/δ)^s)→
      c*δ^(35*ε)*rwProp46Minimum P.card m δ≤(R.image Prod.snd).card:= by
  obtain ⟨c,hc,H⟩:= rw_actual_prop46_original_lower_degree ε hε (B^2) (by exact Nat.one_le_pow _ _ hB)
  have hBR:1≤(B:ℝ):= by exact_mod_cast hB
  have hB0:0<(B:ℝ):= zero_lt_one.trans_le hBR
  refine ⟨c/(B:ℝ)^2,by positivity,?_⟩
  intro N M hMN s hs hs1 P R m δ Δ K hp hi ht hRow hTG hLarge hLocal
  by_cases hP:P.Nonempty
  · by_cases hm:0< m
    · let d:=⌈(m:ℝ)/B⌉₊
      have hD:0< d:= Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hm) hB0)
      have hMd:(m:ℝ)≤(B:ℝ)*d:= by
        have HH:= Nat.le_ceil ((m:ℝ)/B)
        exact ((div_le_iff₀ hB0).1 HH).trans_eq (by ring)
      have hRow':∀p∈P,d≤(rwTubeRow R p).card∧(rwTubeRow R p).card≤ B^2*d:= by
        intro p hp
        refine ⟨Nat.ceil_le.mpr (hRow p hp).1,?_⟩
        exact (hRow p hp).2.trans (by
          have HH:m≤ B*d:= by exact_mod_cast hMd
          exact (Nat.mul_le_mul_left B HH).trans_eq (by ring))
      have HH:= H N M hMN s hs hs1 P hP R d hD hp hi ht hRow' hTG hLarge hLocal
      have hδ:0<δ:= rwScale_pos (by norm_num) N
      have hMin:= rwProp46Minimum_comparable (Nat.cast_nonneg P.card) (Nat.cast_nonneg m) (Nat.cast_nonneg d) hδ hBR hMd
      exact ((mul_le_mul_of_nonneg_left hMin (by positivity : 0≤ c/(B:ℝ)^2*δ^(35*ε))).trans_eq
        (by field_simp [hB0.ne'] <;> ring)).trans HH
    · have hz:m=0:= by omega
      simp only [hz,Nat.cast_zero,rwProp46Minimum,mul_zero,Real.sqrt_zero,zero_mul,zero_div,min_self]
      positivity
  · have hz:P=∅:= Finset.not_nonempty_iff_eq_empty.mp hP
    simp only [hz,Finset.card_empty,Nat.cast_zero,rwProp46Minimum,zero_mul,Real.sqrt_zero,min_self]
    have hδ:0<δ:= rwScale_pos (by norm_num) N
    have hnon:0≤(m:ℝ)/δ:= div_nonneg (Nat.cast_nonneg _) hδ.le
    rw [min_eq_left hnon,min_self,mul_zero]
    positivity

end
end R532
