module

public import EuclideanBallJN.Interior

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
variable {d : ℕ} {Q : Ball d} {f : Point d → ℝ}
variable {t T r : ℝ} {x y : Point d} {E F K O D : Set (Point d)} {τ ε a : ℝ}
theorem kernel_exit_wide (hd : 16 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/512)
    (hx : Q.radius/2 ≤ dist x Q.center) (hy : dist y Q.center ≤ Q.radius/8) :
    kernel t x y ≤ (1/2) * kernel T Q.center y := by
  have ht' := ht.trans_le hT
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hr := Q.pos
  have hu : 3*Q.radius/8 ≤ ‖y-x‖ := by
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle x y Q.center]
  rw [dist_eq_norm] at hy
  rw [kernel_ratio ht hT x y Q.center]
  refine mul_le_mul_of_nonneg_right (le_trans (exp_le_exp.mpr (show _ ≤ (-1:ℝ) from ?_)) ?_)
    (kernel_pos ht' _ _).le
  · have hl := mul_le_mul_of_nonneg_left (log_le_self (div_pos ht' ht).le)
      (show 0 ≤ (d:ℝ)/2 by positivity)
    have hv := div_le_div_of_nonneg_left (sq_nonneg ‖y-Q.center‖) ht hT
    refine (add_le_add hl (add_le_add_right hv _)).trans ?_
    rw [← mul_div_assoc, ← add_div, ← add_div, div_le_iff₀ ht]
    nlinarith [norm_nonneg (y-Q.center), mul_le_mul_of_nonneg_right hd' ht'.le]
  · rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

theorem heat_cross_wide (hd : 16 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/512) (hx : dist x Q.center ≤ Q.radius/2)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (a : ℝ)
    (he : ∀ u ∈ Q.region, u ∈ E → a + 512 < f u)
    (hl : ∀ u ∈ Q.region, u ∈ F → f u ≤ a) :
    heat t x E * heat t x F ≤ 1/32 := by
  let R := Q.radius
  have hr : 0 < R := Q.pos
  have ht2 : 0 < 2*t := by positivity
  let G (y : Point d) := heat (t/2) ((1/2:ℝ) • (y+x)) (E ∩ mirror (y+x) F)
  have hgood (y : Point d) (hy : y ∈ ball x (R/2)) : G y ≤ 1/64 := by
    have hxy : dist x y ≤ Q.radius/2 := (dist_comm _ _).le.trans (mem_ball.mp hy).le
    refine (heat_local_layers (half_pos ht) _ (show 0 < R/4 by positivity)
      (hE.inter (mirror_meas _ hF)) (by norm_num : (0:ℝ) ≤ 1/255) ?_).trans ?_
    · intro u hu hu'
      have hsub := Ball.window hx hxy hu hu'
      obtain ⟨hi,ho⟩ := hf _ hsub
      exact mirror_cross hi ho _ rfl a (fun v hv => he v (hsub hv)) (fun v hv => hl v (hsub hv))
    · have he' := heat_decay (r := R/4) hd (half_pos ht)
        (by unfold R; nlinarith [sq_nonneg Q.radius])
      linarith
  let D := (ball x (R/2))ᶜ
  have hD : MeasurableSet D := measurableSet_ball.compl
  have hi := kernel_integrable ht2 x
  rw [heat_product ht x E hF]
  conv_lhs =>
    rw [← integral_add_right_eq_self _ x]
    simp only [add_sub_cancel_right]
  change (∫ y, kernel (2*t) x y * G y) ≤ _
  let M := fun y => kernel (2*t) x y * (1/64) + D.indicator (kernel (2*t) x) y
  have hm : Integrable M := (hi.mul_const _).add (hi.indicator hD)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y =>
    mul_nonneg (kernel_pos ht2 _ _).le (heat_nonneg (half_pos ht) _ _)) hm ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    have hk := (kernel_pos ht2 x y).le
    change kernel (2*t) x y * G y ≤ kernel (2*t) x y * (1/64) + D.indicator _ y
    by_cases hy : y ∈ ball x (R/2)
    · rw [indicator_of_notMem (show y ∉ D from fun h => h hy), add_zero]
      exact mul_le_mul_of_nonneg_left (hgood y hy) hk
    · rw [indicator_of_mem (show y ∈ D from hy)]
      exact (mul_le_of_le_one_right hk (heat_le_one (half_pos ht) _ _)).trans
        (le_add_of_nonneg_left (by positivity))
  · unfold M
    rw [integral_add (hi.mul_const _) (hi.indicator hD), integral_mul_const,
      kernel_total ht2, integral_indicator hD]
    have hbad : heat (2*t) x D ≤ 1/128 :=
      (heat_outside ht2 x (half_pos hr)).trans
        (heat_decay hd ht2 (by unfold R; nlinarith [sq_nonneg Q.radius]))
    unfold heat at hbad
    linarith

theorem heat_separation_wide (hd : 16 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/512) (hx : dist x Q.center ≤ Q.radius/2)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (a : ℝ)
    (he : ∀ u ∈ Q.region, u ∈ E → a + 512 < f u)
    (hl : ∀ u ∈ Q.region, u ∉ F → f u ≤ a)
    (h : heat t x F ≤ 1/2) : heat t x E ≤ 1/16 := by
  have h1 := heat_cross_wide hd hf ht hT hx hE hF.compl a he hl
  have h2 : 1/2 ≤ heat t x Fᶜ := by linarith [heat_compl ht x hF]
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (heat_nonneg ht x E)]

theorem heat_side_wide (hd : 16 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/512)
    (hx : Q.radius/2 ≤ dist x Q.center) (hK : IsCompact K)
    (hk : K ⊆ closedBall Q.center (Q.radius/8)) :
    heat t x K ≤ 1/2 * heat T Q.center K := by
  have hh := (kernel_integrable (ht.trans_le hT) Q.center).const_mul (1/2)
  refine (setIntegral_mono_on (kernel_integrable ht x).integrableOn hh.integrableOn
    hK.measurableSet (fun _ hy => kernel_exit_wide hd ht hT hscale hx (hk hy))).trans ?_
  rw [integral_const_mul, heat]

theorem heat_iterate_wide (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hscale : d*T ≤ Q.radius^2/512) (hK : IsCompact K) (hk : K ⊆ core Q)
    (hD : volume D ≠ ∞) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hbot : ∀ x, heat τ x K ≤ 1/2 → heat τ x K ≤ heat τ x D + ε)
    (j : ℕ) (hs : K ⊆ above Q f (a + 512*j)) (ht : τ ≤ t) (ht' : t ≤ T)
    (hx : dist x Q.center ≤ Q.radius/2) (hv : heat t x (above Q f a) ≤ 1/2) :
    heat t x K ≤ (1/2:ℝ)^j * heat t x (above Q f a) + heat t x D +
      (ε + 1/2 * heat T Q.center K) := by
  have hT := hτ.trans_le (ht.trans ht')
  have htop := heat_nonneg hT Q.center K
  induction j generalizing a t x with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at hs
    rw [pow_zero, one_mul]
    linarith only [heat_mono (hτ.trans_le ht) x hs, heat_nonneg (hτ.trans_le ht) x D,
      hε, htop]
  | succ j ih =>
    let V := potential (above Q f a)
    let c := (1/2:ℝ)^(j+1)
    let b := ε + 1/2 * heat T Q.center K
    let U (p : State d) := potential K p - c * V p - potential D p - b
    have hc : 0 ≤ c := by unfold c; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have hV : Caloric V := caloric_potential (above_finite Q f a)
    have hU : Caloric U := (((caloric_potential hK.measure_lt_top.ne).sub
      (hV.mul c)).sub (caloric_potential hD)).sub (caloric_const b)
    have hn (t : ℝ) (ht : 0 < t) (x : Point d) : 0 ≤ c * heat t x (above Q f a) :=
      mul_nonneg hc (heat_nonneg ht _ _)
    suffices U (t,x) ≤ 0 by
      change heat t x K - c * heat t x (above Q f a) - heat t x D - b ≤ 0 at this
      change _ ≤ c * _ + _ + b
      linarith
    refine caloric_max (z := Q.center) (r := Q.radius/2) hU hV hτ ?_ ?_ ?_ ?_ ht ht' hx hv
    · rintro ⟨s,y⟩ hy
      change heat s y K - c * heat s y (above Q f a) - heat s y D - b ≤ 1
      linarith only [heat_le_one hy y K, hn s hy y, heat_nonneg hy y D, hb]
    · intro y hy
      have hsub : K ⊆ above Q f a := by
        intro w hw
        have h1 : a + 512*((j+1:ℕ):ℝ) < f w := (hs hw).2
        exact ⟨(hs hw).1, show a < f w by push_cast at h1; linarith [Nat.cast_nonneg (α := ℝ) j]⟩
      have h0 := hbot y ((heat_mono hτ y hsub).trans hy)
      change heat τ y K - c * heat τ y (above Q f a) - heat τ y D - b ≤ 0
      unfold b
      linarith only [h0, hn τ hτ y, htop]
    · intro s hs0 hs1 y hy
      have hp := hτ.trans_le hs0
      have h0 := heat_side_wide hd hp hs1 hscale hy.ge hK hk
      change heat s y K - c * heat s y (above Q f a) - heat s y D - b ≤ 0
      unfold b
      linarith only [h0, hn s hp y, heat_nonneg hp y D, hε]
    · intro s hs0 hs1 y hy heq
      have hp := hτ.trans_le hs0
      change heat s y (above Q f a) = 1/2 at heq
      have hscl : d*s ≤ Q.radius^2/512 :=
        (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg d)).trans hscale
      have hsep := heat_separation_wide hd hf hp hscl hy (above_meas Q hm (a+512))
        (above_meas Q hm a) a (fun _ _ h => h.2)
        (fun w hw h => le_of_not_gt fun hh => h ⟨hw,hh⟩) heq.le
      have h1 : K ⊆ above Q f (a + 512 + 512*j) := by
        rw [show a + 512 + 512*j = a + 512*((j+1:ℕ):ℝ) by push_cast; ring]
        exact hs
      have h2 := ih h1 hs0 hs1 hy (by linarith)
      change heat s y K - c * heat s y (above Q f a) - heat s y D - b ≤ 0
      rw [heq]
      unfold b c
      rw [pow_succ]
      have h3 : heat s y (above Q f (a+512)) ≤ 1/4 := by linarith
      linarith only [h2, mul_le_mul_of_nonneg_left h3
        (by positivity : 0 ≤ (1/2:ℝ)^j)]

theorem heat_levels_wide (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/512)
    (hv : heat T Q.center (above Q f a) ≤ 1/2) (j : ℕ) :
    heat T Q.center (core Q ∩ {x | a + 512*j < f x}) ≤ (1/2:ℝ)^j := by
  let E := core Q ∩ {x | a + 512*j < f x}
  have hE : MeasurableSet E := measurableSet_closedBall.inter (measurableSet_lt measurable_const hm)
  have hsub : E ⊆ above Q f (a + 512*j) := inter_subset_inter_left _ (core_sub Q)
  have hfin : volume E ≠ ∞ := ne_top_of_le_ne_top (above_finite Q f _) (measure_mono hsub)
  by_contra! hh
  let ε := (heat T Q.center E - (1/2:ℝ)^j)/8
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) (by norm_num)
  obtain ⟨K,hKE,hK,h1⟩ := heat_compact hT Q.center hE hfin hε
  obtain ⟨O,hKO,hO,hvO,h2⟩ := heat_open hT Q.center hK hε
  obtain ⟨τ,hτ,hτT,h3⟩ := heat_bottom hT hK hO hKO hε
  have h4 := heat_iterate_wide hd hf hm hscale hK (hKE.trans inter_subset_left)
    (ne_top_of_le_ne_top hvO (measure_mono sdiff_subset)) hτ hε.le h3 j
    (hKE.trans hsub) hτT le_rfl (by rw [dist_self]; exact (half_pos Q.pos).le) hv
  have h5 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1/2:ℝ)^j)
  change (1/2:ℝ)^j < heat T Q.center E at hh
  unfold ε at h1 h2
  dsimp only [ε] at h4
  linarith only [h1,h2,h4,h5,hh]

theorem core_levels_wide (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/512) {a : ℝ} (ha : NearMedian T Q.center f a)
    (j : ℕ) : heat T Q.center (core Q ∩ {y | 1 + 512*j < |f y - a|}) ≤
      2 * (1/2:ℝ)^j := by
  have hi := heat_levels_wide hd hf hm hT hscale (a := a)
    ((heat_mono hT Q.center inter_subset_right).trans ha.1) j
  have h0 : above Q (fun y => -f y) (1-a) ⊆ {y | f y < a-1} := by
    intro y hy
    have h' : 1-a < -f y := hy.2
    show f y < a-1
    linarith
  have hl := heat_levels_wide hd hf.neg hm.neg hT hscale
    ((heat_mono hT Q.center h0).trans ha.2) j
  rw [two_mul]
  refine le_trans (heat_cover hT Q.center
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm))
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm.neg)) ?_) (add_le_add hi hl)
  intro y hy
  rcases lt_abs.mp (show 1+512*j < |f y - a| from hy.2) with h|h
  · exact Or.inl ⟨hy.1, show a + 512*j < f y by linarith⟩
  · exact Or.inr ⟨hy.1, show 1-a + 512*j < -f y by linarith⟩

theorem core_tail_wide (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/512) {a : ℝ} (ha : NearMedian T Q.center f a)
    (u : ℝ) : heat T Q.center (core Q ∩ {y | u < |f y - a|}) ≤ 8 * exp (-u/1024) := by
  rcases le_total u 1 with hu|hu
  · exact (heat_le_one hT _ _).trans ((show (1:ℝ) ≤ 2*(1/2)^0 by norm_num).trans
      (exp_scale (by norm_num; linarith)))
  let j := ⌊(u-1)/512⌋₊
  have hj : (j:ℝ) ≤ (u-1)/512 := Nat.floor_le (by linarith)
  have hj' : (u-1)/512 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine le_trans (heat_mono hT _ ?_)
    ((core_levels_wide hd hf hm hT hscale ha j).trans (exp_scale (by linarith)))
  exact fun y hy => ⟨hy.1, lt_of_le_of_lt (by linarith : 1+512*(j:ℝ) ≤ u) hy.2⟩
-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
