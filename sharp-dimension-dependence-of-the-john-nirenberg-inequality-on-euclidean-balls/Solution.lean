module

public import Mathlib
public import EuclideanBallJN
public import PaperV2.Conditioned
public import PaperV2.FullGaussian
public import PaperV2.Path
public import PaperV2.Prefactor
public import PaperV2.LocalPlateau
public import PaperV2.GlobalPlateau
public import PaperV2.VariableRate
public import PaperV2.VariableLower

/-!
# Sharp dimension dependence of the John–Nirenberg inequality on Euclidean balls

Hexagon 2612.06035v2, Yibo Peng, Haotian Tang and Zhihao Zheng.

All balls have positive real radius. Local hypotheses constrain the function only
on the specified parent. The Gaussian scale is the root mean square radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 2400000

/-!
### Positive dimensions in the variable-prefactor estimate

The original heat iteration uses a sufficient cutoff of sixteen. Here we
keep its geometric scales and use exp(7) ≥ 128 in the separation step.
Keeping the factor 80d in the rough bound gives 4√d after the fourth-root
estimate. This also covers dimensions below the previous cutoff of eighty.
-/

namespace EuclideanBallJN.PositiveDimension

open Metric Set Filter Topology Real
open scoped NNReal Real

variable {d : ℕ} {Q : Ball d} {f : Point d → ℝ}
variable {x y : Point d} {t T r : ℝ} {E F K D : Set (Point d)} {τ ε a : ℝ}

/-- The kernel at the lateral boundary costs at most half the initial kernel. -/
theorem kernel_exitAll (hd : 1 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/1024)
    (hx : Q.radius/2 ≤ dist x Q.center) (hy : dist y Q.center ≤ Q.radius/8) :
    kernel t x y ≤ (1/2) * kernel T Q.center y := by
  have ht' := ht.trans_le hT
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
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

/-- Integrate the boundary estimate over a compact target. -/
theorem heat_sideAll (hd : 1 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/1024)
    (hx : Q.radius/2 ≤ dist x Q.center) (hK : IsCompact K)
    (hk : K ⊆ closedBall Q.center (Q.radius/8)) :
    heat t x K ≤ 1/2 * heat T Q.center K := by
  have hh := (kernel_integrable (ht.trans_le hT) Q.center).const_mul (1/2)
  refine (setIntegral_mono_on (kernel_integrable ht x).integrableOn hh.integrableOn
    hK.measurableSet (fun _ hy => kernel_exitAll hd ht hT hscale hx (hk hy))).trans ?_
  rw [integral_const_mul, heat]

/-- Seven exponential units suffice to make the error at most one part in 128. -/
theorem heat_decayAll (hd : 1 ≤ d) (ht : 0 < t) (h : 64 * d*t ≤ r^2) :
    exp (d - r^2/(2*t)) ≤ 1/128 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (32:ℝ)*d ≤ r^2/(2*t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [← neg_sub, exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h7 : (128:ℝ) ≤ exp 7 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 7
    rw [← exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  exact h7.trans (exp_le_exp.mpr (by linarith))

/-- The reflected layer estimate separates levels at distance 512. -/
theorem heat_crossAll (hd : 1 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/1024) (hx : dist x Q.center ≤ Q.radius/2)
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
    · have he' := heat_decayAll (r := R/4) hd (half_pos ht)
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
        (heat_decayAll hd ht2 (by unfold R; nlinarith [sq_nonneg Q.radius]))
    unfold heat at hbad
    linarith

/-- At every interior space-time point, a gap of 512 sends mass
at most one half to mass at most one sixteenth. -/
theorem heat_separationAll (hd : 1 ≤ d) (hf : OscOn Q f)
    (ht : 0 < t) (hT : d*t ≤ Q.radius^2/1024) (hx : dist x Q.center ≤ Q.radius/2)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (a : ℝ)
    (he : ∀ u ∈ Q.region, u ∈ E → a + 512 < f u)
    (hl : ∀ u ∈ Q.region, u ∉ F → f u ≤ a)
    (h : heat t x F ≤ 1/2) : heat t x E ≤ 1/16 := by
  have h1 := heat_crossAll hd hf ht hT hx hE hF.compl a he hl
  have h2 : 1/2 ≤ heat t x Fᶜ := by linarith [heat_compl ht x hF]
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (heat_nonneg ht x E)]

/-- Iterate the caloric maximum principle with a fixed compact target. -/
theorem heat_iterateAll (hd : 1 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hscale : d*T ≤ Q.radius^2/1024) (hK : IsCompact K) (hk : K ⊆ core Q)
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
      have h0 := heat_sideAll hd hp hs1 hscale hy.ge hK hk
      change heat s y K - c * heat s y (above Q f a) - heat s y D - b ≤ 0
      unfold b
      linarith only [h0, hn s hp y, heat_nonneg hp y D, hε]
    · intro s hs0 hs1 y hy heq
      have hp := hτ.trans_le hs0
      change heat s y (above Q f a) = 1/2 at heq
      have hscl : d*s ≤ Q.radius^2/1024 :=
        (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg d)).trans hscale
      have hsep := heat_separationAll hd hf hp hscl hy (above_meas Q hm (a+512))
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

/-- Pass from compact targets to the level sets by regularity of the heat measure. -/
theorem heat_levelsAll (hd : 1 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024)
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
  have h4 := heat_iterateAll hd hf hm hscale hK (hKE.trans inter_subset_left)
    (ne_top_of_le_ne_top hvO (measure_mono sdiff_subset)) hτ hε.le h3 j
    (hKE.trans hsub) hτT le_rfl (by rw [dist_self]; exact (half_pos Q.pos).le) hv
  have h5 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1/2:ℝ)^j)
  change (1/2:ℝ)^j < heat T Q.center E at hh
  unfold ε at h1 h2
  dsimp only [ε] at h4
  linarith only [h1,h2,h4,h5,hh]

/-- Sum the two one-sided estimates around a near median. -/
theorem core_levelsAll (hd : 1 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024) {a : ℝ} (ha : NearMedian T Q.center f a)
    (j : ℕ) : heat T Q.center (core Q ∩ {y | 1 + 512*j < |f y - a|}) ≤
      2 * (1/2:ℝ)^j := by
  have hi := heat_levelsAll hd hf hm hT hscale (a := a)
    ((heat_mono hT Q.center inter_subset_right).trans ha.1) j
  have h0 : above Q (fun y => -f y) (1-a) ⊆ {y | f y < a-1} := by
    intro y hy
    have h' : 1-a < -f y := hy.2
    show f y < a-1
    linarith
  have hl := heat_levelsAll hd hf.neg hm.neg hT hscale
    ((heat_mono hT Q.center h0).trans ha.2) j
  rw [two_mul]
  refine le_trans (heat_cover hT Q.center
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm))
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm.neg)) ?_) (add_le_add hi hl)
  intro y hy
  rcases lt_abs.mp (show 1+512*j < |f y - a| from hy.2) with h|h
  · exact Or.inl ⟨hy.1, show a + 512*j < f y by linarith⟩
  · exact Or.inr ⟨hy.1, show 1-a + 512*j < -f y by linarith⟩

/-- Convert the geometric estimate into a continuous exponential bound. -/
theorem core_tailAll (hd : 1 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024) {a : ℝ} (ha : NearMedian T Q.center f a)
    (u : ℝ) : heat T Q.center (core Q ∩ {y | u < |f y - a|}) ≤ 8 * exp (-u/1024) := by
  rcases le_total u 1 with hu|hu
  · exact (heat_le_one hT _ _).trans ((show (1:ℝ) ≤ 2*(1/2)^0 by norm_num).trans
      (exp_scale (by norm_num; linarith)))
  let j := ⌊(u-1)/512⌋₊
  have hj : (j:ℝ) ≤ (u-1)/512 := Nat.floor_le (by linarith)
  have hj' : (u-1)/512 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine le_trans (heat_mono hT _ ?_)
    ((core_levelsAll hd hf hm hT hscale ha j).trans (exp_scale (by linarith)))
  exact fun y hy => ⟨hy.1, lt_of_le_of_lt (by linarith : 1+512*(j:ℝ) ≤ u) hy.2⟩

/-- The kernel at the ball radius accounts for at least one part in 10d. -/
theorem edge_massAll (Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) (hd : 1 ≤ d) :
    1 ≤ (10*d:ℝ) * (edge d t * Q.mass) := by
  let B : Ball d := ⟨Q.center,4*Q.radius,by have := Q.pos; positivity⟩
  let c := peak d t * exp (-4*d)
  have hp := peak_pos d ht
  have hc : 0 < c := mul_pos hp (exp_pos _)
  have hcp : c ≤ peak d t := mul_le_of_le_one_right hp.le
    (exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hw : heat t Q.center B.region ≤ B.mass*c + (edge d t * Q.mass)*log (peak d t/c) := by
    have hw' := weak_integral hc hcp ((kernel_integrable ht Q.center).restrict (s := B.region))
      (fun _ => (kernel_pos ht _ _).le) (kernel_bound ht _) (A := edge d t * Q.mass)
      (fun a ha => le_trans (b := volume.real {y | a < kernel t Q.center y})
        (by
          rw [Measure.real, Measure.restrict_apply' B.meas, kernel_level ht _ ha]
          exact measureReal_mono inter_subset_left measure_ball_lt_top.ne)
        (kernel_weak Q ht hs ha))
    simpa only [heat, Ball.mass, Measure.real, Measure.restrict_apply_univ] using hw'
  have hl : log (peak d t/c) = 4*d := by
    rw [log_div hp.ne' hc.ne']
    unfold c
    rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
    ring
  have hM : B.mass*c ≤ edge d t * Q.mass := by
    have hm : B.mass = (4:ℝ)^d * Q.mass := by
      rw [B.mass_eq, Q.mass_eq]
      change (4*Q.radius)^d * _ = _
      rw [mul_pow, mul_assoc]
    rw [hm, edge]
    unfold c
    have hex : (4:ℝ)^d * exp (-4*d) ≤ exp (-(d:ℝ)/2) := by
      rw [← exp_log (show (0:ℝ)<4^d by positivity), log_pow, ← exp_add, exp_le_exp]
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [mul_le_mul_of_nonneg_left hex (mul_pos hp Q.mass_pos).le]
  have h0 : heat t Q.center (ball Q.center (4*Q.radius))ᶜ ≤ 1/2 := by
    refine (heat_outside ht _ (by linarith [Q.pos] : 0 < 4*Q.radius)).trans ?_
    rw [show (4*Q.radius)^2/(2*t) = 4*d by rw [div_eq_iff (by positivity)]; linarith,
      ← neg_sub, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (4*d-(d:ℝ))])
  have h1 := heat_compl ht Q.center B.meas
  change heat t Q.center B.regionᶜ ≤ 1/2 at h0
  rw [hl] at hw
  nlinarith only [h1, h0, hM, hw,
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d by linarith)
      (mul_pos (edge_pos d ht) Q.mass_pos).le]

/-- Compare uniform ball probabilities with the heat measure. -/
theorem prob_le_heatAll (Q : Ball d) (ht : 0 < t) (hs : d*t = 2*Q.radius^2) (hd : 1 ≤ d)
    (hE : MeasurableSet E) : Q.prob E ≤ (10*d:ℝ) * heat t Q.center (Q.region ∩ E) := by
  have hv : volume (Q.region ∩ E) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt Q.vfinite).ne
  have h1 : volume.real (Q.region ∩ E) * edge d t ≤ heat t Q.center (Q.region ∩ E) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hv) (kernel_integrable ht _).integrableOn
      (Q.meas.inter hE) (fun _ hy => kernel_edge ht hs hy.1)
  rw [Ball.prob, div_le_iff₀ Q.mass_pos]
  have h2 := mul_le_mul_of_nonneg_left (edge_massAll Q ht hs hd) (measureReal_nonneg
    (μ := volume) (s := Q.region ∩ E))
  linarith only [h2, mul_le_mul_of_nonneg_right h1
    (show 0 ≤ 10*(d:ℝ)*Q.mass by have := Q.mass_pos; positivity)]

/-- Keep the linear dimension factor before taking the fourth root. -/
theorem roughAll (hd : 1 ≤ d) (Q : Ball d) (f : Point d → ℝ)
    (hf : space .whole .one Q f) (hn : seminorm .whole .one Q f ≤ 1)
    (hb : ∃ M, ∀ x, |f x| ≤ M) :
    ∃ a : ℝ, ∀ u : ℝ, 0 < u →
      Q.prob {y | u < |f y - a|} ≤ 80*(d:ℝ)*exp (-u/1024) := by
  have hq := Q.pos
  let B : Ball d := ⟨Q.center, 64*Q.radius, by positivity⟩
  have hsub : Q.region ⊆ B.region := ball_subset_ball (show Q.radius ≤ 64*Q.radius by linarith)
  have ho : OscOn B f := fun P _ =>
    ⟨(hf P).integrable (by norm_num [Moment.power]), seminorm_unit_iff.mp hn P trivial⟩
  obtain ⟨g,hm,hb',hg,he⟩ := ho.meas_rep hb
  have heQ : f =ᵐ[volume.restrict Q.region] g :=
    ae_mono (Measure.restrict_mono hsub le_rfl) he
  let t := 2*Q.radius^2 / (d:ℝ)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 < (d:ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hs : (d:ℝ)*t = 2*Q.radius^2 := mul_div_cancel₀ _ h0.ne'
  have hscale : (d:ℝ)*t ≤ B.radius^2/1024 := by
    change _ ≤ (64*Q.radius)^2/1024
    nlinarith [sq_nonneg Q.radius]
  have hk : Q.region ⊆ core B := by
    exact ball_subset_closedBall.trans
      (closedBall_subset_closedBall (show Q.radius ≤ 64*Q.radius/8 by linarith))
  obtain ⟨a,ha⟩ := median_exists ht B.center hm hb'
  refine ⟨a, ?_⟩
  intro u _
  let E := {y | u < |g y - a|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by fun_prop : Measurable fun y => |g y - a|)
  have hset : {y | u < |f y-a|} =ᵐ[Q.law] E := by
    have he' : f =ᵐ[Q.law] g := Measure.ae_smul_measure heQ (volume Q.region)⁻¹
    filter_upwards [he'] with y hy
    simp [E,hy]
  rw [← Q.law_real, measureReal_congr hset, Q.law_real]
  have h1 := (heat_mono ht Q.center (inter_subset_inter_left E hk)).trans
    (core_tailAll (by omega) hg hm ht hscale ha u)
  refine (prob_le_heatAll Q ht hs (by omega) hE).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith : 10*(d:ℝ)*8 ≤ 80*(d:ℝ)) (exp_pos _).le

/-- Recover the square root prefactor for bounded inputs in every positive dimension. -/
theorem bounded_rateAll (hd : 1 ≤ d)
    (Q : Ball d) (f : Point d → ℝ) (hf : space .whole .one Q f)
    (hn : seminorm .whole .one Q f ≤ 1) (hb : ∃ M, ∀ x, |f x| ≤ M)
    (t : ℝ) (ht : 0 < t) :
    tail Q f t ≤ 4*√(d:ℝ)*exp (-t/16384) := by
  have hdim : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  obtain ⟨a,ha⟩ := roughAll hd Q f hf hn hb
  have hm := seminorm_unit_iff.mp hn Q (tested_self _ _)
  have bound := Q.prob_le_one {x | t < |f x-mean Q f|}
  change tail Q f t ≤ 1 at bound
  have hpos : 0 ≤ tail Q f t := div_nonneg measureReal_nonneg Q.mass_pos.le
  have hx : 0 ≤ 4*√(d:ℝ)*exp (-t/16384) := by positivity
  by_cases h4 : 4 ≤ t
  · have hu := (tail_recenter h4 a hf.integrable hm).trans
          (mul_le_mul_of_nonneg_left (ha (t/4) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))
    change tail Q f t ≤ 2*(80*(d:ℝ)*exp (-(t/4)/1024)) at hu
    have hq := pow_le_pow_left₀ hpos bound 3
    have h4' : (tail Q f t)^4 ≤ tail Q f t := by nlinarith [mul_le_mul_of_nonneg_left hq hpos]
    have exp4 : (exp (-t/16384))^4 = exp (-(t/4)/1024) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hr : (4*√(d:ℝ)*exp (-t/16384))^4 = 256*(d:ℝ)^2*exp (-(t/4)/1024) := by
      rw [mul_pow,mul_pow,exp4,show (√(d:ℝ))^4 = ((√(d:ℝ))^2)^2 by ring,Real.sq_sqrt hd0]; ring
    apply le_of_not_gt; intro h'
    have hh := pow_lt_pow_left₀ h' hx (by norm_num : 4 ≠ 0)
    rw [hr] at hh
    have hcoef : 2*(80*(d:ℝ)) ≤ 256*(d:ℝ)^2 := by nlinarith
    linarith only [hh,h4',hu,mul_le_mul_of_nonneg_right hcoef (exp_pos (-(t/4)/1024)).le]
  · have hex := Real.add_one_le_exp (-t/16384)
    have hs : 1 ≤ √(d:ℝ) := (le_sqrt (by norm_num) hd0).mpr (by linarith)
    apply bound.trans
    nlinarith [mul_le_mul_of_nonneg_right hs (exp_pos (-t/16384)).le]

/-- Upper direction of manuscript Remark 5.2. Inputs need not be bounded. -/
theorem rate_upperAll (hd : 1 ≤ d) :
    ∀ (Q : Ball d) (f : Point d → ℝ), space .whole .one Q f →
      seminorm .whole .one Q f ≤ 1 → ∀ t : ℝ, 0 < t →
      tail Q f t ≤ 4*√(d:ℝ)*exp (-t/32768) := by
  intro Q f hf hn t ht
  refine limit_tail (a := fun n x => clip n (f x)) (fun x => clip_tendsto (f x))
    (mean_clip_limit hf.integrable) t ?_
  intro n
  let g (x : Point d) := clip n (f x)
  have hg : space .whole .one Q g := hf.clip_mem' n
  have hs : seminorm .whole .one Q (fun x => (1/2 : ℝ) * g x) ≤ 1 := by
    apply seminorm_unit_iff.mpr
    intro B hB
    have hi : Integrable f (volume.restrict B.region) :=
      memLp_one_iff_integrable.mp (hf.at_ball hB)
    have hh : osc .one B g ≤ 2 * osc .one B f := osc_clip hi n
    have hh' := seminorm_unit_iff.mp hn B hB
    simp only [osc, mean_smul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    change 1/2 * osc .one B g ≤ 1
    linarith
  have hb : ∃ A : ℝ, ∀ x, |(1/2 : ℝ) * g x| ≤ A := by
    refine ⟨n, fun x => ?_⟩
    rw [abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
    have h₁ : |g x| ≤ n := clip_bound _ _
    linarith [abs_nonneg (g x)]
  have he := bounded_rateAll hd Q _ (hg.const_mul (1/2)) hs hb (t/2) (by positivity)
  rw [show -(t/2) / 16384 = -t/32768 by ring] at he
  refine le_trans (Q.prob_mono ?_) he
  intro x hx
  change t < |g x - mean Q g| at hx
  change t/2 < |1/2 * g x - mean Q (fun y => 1/2 * g y)|
  rw [mean_smul, ← mul_sub, abs_mul, abs_of_pos (show 0 < (1/2 : ℝ) by norm_num)]
  linarith


end EuclideanBallJN.PositiveDimension

namespace Q18

open EuclideanBallJN (Ball mean osc OscOn tests space seminorm denominator inSpace normBound validDenom globalRate localRate)
open Filter


/-- The Euclidean space of real dimension d with its Euclidean norm and Lebesgue volume. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- A solid Euclidean ball with arbitrary center and finite positive radius. -/
def IsBall (B : Set (E d)) : Prop :=
  ∃ (z : E d) (r : ℝ), 0 < r ∧ B = Metric.ball z r

/-- The unit ball U centered at the origin in dimension d. -/
def unitBall (d : ℕ) : Set (E d) :=
  Metric.ball (0 : E d) 1

/-- The probability P_B obtained by normalizing Lebesgue measure on B. -/
def uniform (B : Set (E d)) : Measure (E d) :=
  ProbabilityTheory.cond volume B

/-- The average f_B with respect to P_B. -/
def ballMean (f : E d → ℝ) (B : Set (E d)) : ℝ :=
  ∫ x, f x ∂(uniform B)

/-- The normalized Lᵖ mean oscillation about f_B for a real exponent p. -/
def oscillation (p : ℝ) (f : E d → ℝ) (B : Set (E d)) : ℝ :=
  Real.rpow (∫ x, Real.rpow (|f x - ballMean f B|) p ∂(uniform B)) (1 / p)

/-- Membership in Lᵖ on the parent Q and the bound N_{p,Q}(f) ≤ K.
The subballs include Q. There is no hypothesis on f outside Q. -/
def LocalBound (p K : ℝ) (f : E d → ℝ) (Q : Set (E d)) : Prop :=
  MemLp f (ENNReal.ofReal p) (volume.restrict Q) ∧
    ∀ B : Set (E d), IsBall B → B ⊆ Q → oscillation p f B ≤ K

/-- Local Lᵖ membership throughout ℝᵈ and the bound N_p(f) ≤ K on all balls. -/
def GlobalBound (p K : ℝ) (f : E d → ℝ) : Prop :=
  ∀ B : Set (E d), IsBall B →
    MemLp f (ENNReal.ofReal p) (volume.restrict B) ∧ oscillation p f B ≤ K

/-- The strict tail probability of |X − a| at level t under P. -/
def tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (a t : ℝ) : ℝ :=
  P.real {x | t < |X x - a|}

/-- The strict tail on Q centered at the ball average. -/
def ballTail (f : E d → ℝ) (Q : Set (E d)) (t : ℝ) : ℝ :=
  tail (uniform Q) f (ballMean f Q) t

/-- Equation (1.1) on Q with fixed prefactor two and denominator D. -/
def FixedTail (f : E d → ℝ) (Q : Set (E d)) (D : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ballTail f Q t ≤ 2 * Real.exp (-t / D)

/-- Infimum of the positive real denominators valid for every parent ball and every
locally admissible function on that ball. An empty feasible set has infimum infinity. -/
def localDenominator (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ D : ℝ, 0 < D ∧ v = ENNReal.ofReal D ∧
    ∀ Q : Set (E d), IsBall Q → ∀ f : E d → ℝ, LocalBound p 1 f Q → FixedTail f Q D}

/-- Infimum of the positive real denominators valid for every globally admissible
function on every ball, again with the fixed prefactor two. -/
def globalDenominator (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ D : ℝ, 0 < D ∧ v = ENNReal.ofReal D ∧
    ∀ f : E d → ℝ, GlobalBound p 1 f → ∀ Q : Set (E d), IsBall Q → FixedTail f Q D}

/-- Every open ball in the comparison problem has a bundled representative. -/
theorem realize {B : Set (E d)} (hB : IsBall B) : ∃ P : Ball d, B = P.region := by
  rcases hB with ⟨z,r,hr,rfl⟩
  exact ⟨⟨z,r,hr⟩,rfl⟩

/-- A bundled ball always has a positive radius. -/
theorem isBall_region (B : Ball d) : IsBall B.region :=
  ⟨B.center,B.radius,B.pos,rfl⟩

/-- Normalized restriction agrees with the probability used by the ball proofs. -/
theorem uniform_eq (B : Ball d) : uniform B.region = B.law := rfl

/-- The two conventions for the average coincide even before integrability is imposed. -/
theorem mean_eq (B : Ball d) (f : E d → ℝ) : ballMean f B.region = mean B f :=
  B.law_integral f

/-- There is no measurability restriction on events in this comparison. -/
theorem prob_eq (B : Ball d) (S : Set (E d)) : (uniform B.region).real S = B.prob S :=
  B.law_real S

/-- Identify strict deviations about the ordinary mean. -/
theorem tail_eq (B : Ball d) (f : E d → ℝ) (t : ℝ) :
    ballTail f B.region t = EuclideanBallJN.tail B f t := by
  unfold ballTail tail EuclideanBallJN.tail
  rw [mean_eq, prob_eq]

/-- The real exponent convention is the normalized power about the same mean. -/
theorem osc_eq (B : Ball d) (p : ℝ) (f : E d → ℝ) :
    oscillation p f B.region = EuclideanBallJN.oscillation p B f := by
  change Real.rpow (ballMean (fun x => Real.rpow |f x - ballMean f B.region| p) B.region)
    (1 / p) = _
  rw [mean_eq,mean_eq,one_div] <;> rfl

/-- The two endpoint oscillations are the first moment and root mean square. -/
theorem osc_one (B : Ball d) (f : E d → ℝ) :
    oscillation 1 f B.region = osc .one B f := by
  simp [osc_eq, EuclideanBallJN.oscillation, osc]

/-- Absolute values disappear after squaring. -/
theorem osc_two (B : Ball d) (f : E d → ℝ) :
    oscillation 2 f B.region = osc .two B f := by
  simp [osc_eq, EuclideanBallJN.oscillation, osc, Real.sqrt_eq_rpow, one_div]

/-- Subball tests and the ambient membership condition are exactly the local hypotheses. -/
theorem local_iff (B : Ball d) (p : ℝ) (f : E d → ℝ) :
    LocalBound p 1 f B.region ↔ inSpace .parent p B f ∧ normBound .parent p B f := by
  simp only [normBound, iSup_le_iff, ENNReal.ofReal_le_one, inSpace, LocalBound]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,fun P hP => ?_⟩
    rw [← osc_eq]
    exact h' _ (isBall_region P) hP
  · rintro ⟨h,h'⟩
    refine ⟨h,fun S hS hsub => ?_⟩
    obtain ⟨P,rfl⟩ := realize hS
    rw [osc_eq]
    exact h' P hsub

/-- The whole-space conditions do not depend on which ball is observed. -/
theorem global_iff (B : Ball d) (p : ℝ) (f : E d → ℝ) :
    GlobalBound p 1 f ↔ inSpace .whole p B f ∧ normBound .whole p B f := by
  simp only [normBound, iSup_le_iff, ENNReal.ofReal_le_one, inSpace, GlobalBound]
  constructor
  · intro h
    refine ⟨fun P => (h _ (isBall_region P)).1, fun P _ => ?_⟩
    rw [← osc_eq]
    exact (h _ (isBall_region P)).2
  · rintro ⟨h,h'⟩ S hS
    obtain ⟨P,rfl⟩ := realize hS
    rw [osc_eq]
    exact ⟨h P,h' P trivial⟩

/-- Admissibility is a universal statement about all positive levels. -/
theorem fixed_iff (B : Ball d) (f : E d → ℝ) (D : ℝ) :
    FixedTail f B.region D ↔
      ∀ t : ℝ, 0 < t → EuclideanBallJN.tail B f t ≤ 2 * Real.exp (-t / D) := by
  simp only [FixedTail, tail_eq]

/-- Convert the infimum of a feasible set to a nested infimum without assuming attainment. -/
theorem feasible_inf (A : ℝ → Prop) :
    sInf {v : ℝ≥0∞ | ∃ D : ℝ, 0 < D ∧ v = ENNReal.ofReal D ∧ A D} =
      ⨅ (D : ℝ) (_ : 0 < D) (_ : A D), ENNReal.ofReal D := by
  apply le_antisymm
  · exact le_iInf fun D => le_iInf fun hD => le_iInf fun ha =>
      sInf_le ⟨D,hD,rfl,ha⟩
  · apply le_sInf
    rintro v ⟨D,hD,rfl,ha⟩
    exact iInf_le_of_le D (iInf_le_of_le hD (iInf_le_of_le ha le_rfl))

/-- Equality of the local denominator infima, including empty feasible sets. -/
theorem local_eq (d : ℕ) (p : ℝ) : localDenominator d p = denominator .parent p d := by
  have hv (D : ℝ) :
      (∀ Q : Set (E d), IsBall Q → ∀ f : E d → ℝ, LocalBound p 1 f Q → FixedTail f Q D) ↔
      validDenom .parent p d D := by
    constructor
    · intro h B f h₁ h₂
      exact (fixed_iff B f D).mp (h _ (isBall_region B) f ((local_iff B p f).mpr ⟨h₁,h₂⟩))
    · intro h Q hQ f hf
      obtain ⟨B,rfl⟩ := realize hQ
      obtain ⟨h₁,h₂⟩ := (local_iff B p f).mp hf
      exact (fixed_iff B f D).mpr (h B f h₁ h₂)
  unfold localDenominator denominator
  simp_rw [hv]
  exact feasible_inf _

/-- Equality of the global infima after changing the order of universal quantification. -/
theorem global_eq (d : ℕ) (p : ℝ) : globalDenominator d p = denominator .whole p d := by
  have hv (D : ℝ) :
      (∀ f : E d → ℝ, GlobalBound p 1 f → ∀ Q : Set (E d), IsBall Q → FixedTail f Q D) ↔
      validDenom .whole p d D := by
    constructor
    · intro h B f h₁ h₂
      exact (fixed_iff B f D).mp (h f ((global_iff B p f).mpr ⟨h₁,h₂⟩) _ (isBall_region B))
    · intro h f hf Q hQ
      obtain ⟨B,rfl⟩ := realize hQ
      obtain ⟨h₁,h₂⟩ := (global_iff B p f).mp hf
      exact (fixed_iff B f D).mpr (h B f h₁ h₂)
  unfold globalDenominator denominator
  simp_rw [hv]
  exact feasible_inf _

/-- Theorem 1.1, equations (1.2) and (1.3). Both comparisons use the same absolute
constants and threshold, uniformly over the full real interval 1 ≤ p ≤ 2. -/
theorem sharp_dimension_dependence :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        ENNReal.ofReal (c * Real.sqrt d) ≤ localDenominator d p ∧
        localDenominator d p ≤ ENNReal.ofReal (C * Real.sqrt d) ∧
        ENNReal.ofReal (c * Real.log d / Real.log (Real.log d)) ≤ globalDenominator d p ∧
        globalDenominator d p ≤ ENNReal.ofReal (C * Real.log d / Real.log (Real.log d)) := by
  obtain ⟨n,hn⟩ := EuclideanBallJN.sharp_dimension_dependence
  refine ⟨1/66048,64000000,max n 16,by norm_num,by norm_num,by omega,?_⟩
  intro d hd p hp hp'
  obtain ⟨hl,hu,gl,gu⟩ := hn d (by omega) p hp hp'
  have hg : 0 ≤ globalRate d :=
    zero_le_one.trans (EuclideanBallJN.globalRate_ge (by omega))
  rw [local_eq, global_eq, mul_div_assoc, mul_div_assoc]
  refine ⟨hl,hu,?_,?_⟩
  · exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/66048 ≤ 1/8192) hg)).trans gl
  · exact gu.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by norm_num : (65536:ℝ) ≤ 64000000) hg))

/-- The bounded Borel class used in the Gaussian argument in Sections 2 and 3. -/
def BoundedBorel (f : E d → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- The full Gaussian γ_{z,s}, the law of z + (s / √d) G for standard Gaussian G. -/
def gaussian (z : E d) (s : ℝ) : Measure (E d) :=
  (ProbabilityTheory.stdGaussian (E d)).map (fun x => z + (s / Real.sqrt d) • x)

/-- The law ν_{z,s} conditioned on the ball of radius 2s about z. -/
def truncatedGaussian (z : E d) (s : ℝ) : Measure (E d) :=
  ProbabilityTheory.cond (gaussian z s) (Metric.ball z (2 * s))

/-- The mean m(z,s) under the conditioned Gaussian. -/
def interiorMean (f : E d → ℝ) (z : E d) (s : ℝ) : ℝ :=
  ∫ x, f x ∂(truncatedGaussian z s)

/-- A local first-moment bound yields the unbundled integrability and oscillation tests. -/
theorem local_tests {B : Ball d} {f : E d → ℝ} (hf : LocalBound 1 1 f B.region) :
    OscOn B f := by
  intro P hP
  have h : MemLp f 1 (volume.restrict B.region) := by simpa using hf.1
  refine ⟨memLp_one_iff_integrable.mp (h.mono_measure (Measure.restrict_mono hP le_rfl)),?_⟩
  rw [← osc_one]
  exact hf.2 _ (isBall_region P) hP

open EuclideanBallJN (kernel kernel_total kernel_cont kernel_pos)

/-- The Gaussian heat density has total mass one. -/
theorem heat_probability (z : E d) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (EuclideanBallJN.PaperV2.gaussian z t) := by
  have h := EuclideanBallJN.PaperV2.gaussian_real z ht Set.univ
  rw [EuclideanBallJN.heat_univ ht] at h
  have htop : EuclideanBallJN.PaperV2.gaussian z t Set.univ ≠ ⊤ := by
    intro he
    simp [Measure.real, he] at h
  constructor
  rw [← ENNReal.ofReal_toReal htop, ← Measure.real, h]
  norm_num

/-- Evaluate the density's characteristic function by cancelling the normalization
against the zero-frequency Gaussian integral. -/
theorem heat_char (z w : E d) {t : ℝ} (ht : 0 < t) :
    charFun (EuclideanBallJN.PaperV2.gaussian z t) w =
      Complex.exp (-(t:ℂ) * (‖w‖:ℂ)^2 / 4) *
        Complex.exp ((inner ℝ z w : ℂ) * Complex.I) := by
  let b : ℂ := ↑(1/t : ℝ)
  let N : ℂ := ↑((Real.sqrt (Real.pi*t))^d)
  have hb : 0 < b.re := by
    simpa only [b, Complex.ofReal_re] using (show (0:ℝ) < 1/t by positivity)
  have hk (v : E d) :
      (kernel t 0 v : ℂ) = Complex.exp (-b * (‖v‖:ℂ)^2) / N := by
    unfold kernel N b
    rw [sub_zero, Complex.ofReal_div, Complex.ofReal_exp]
    push_cast
    congr 2 <;> ring
  have hn : (∫ v : E d, Complex.exp (-b * (‖v‖:ℂ)^2)) / N = 1 := by
    rw [← integral_div]
    simp_rw [← hk]
    rw [integral_complex_ofReal, kernel_total ht, Complex.ofReal_one]
  have hx : Complex.I ^ 2 * (‖w‖:ℂ)^2 / (4*b) = -(t:ℂ) * (‖w‖:ℂ)^2 / 4 := by
    have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    unfold b
    rw [Complex.I_sq, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
    <;> ring
  rw [charFun_apply, EuclideanBallJN.PaperV2.gaussian,
    integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (kernel t z y))
      (ENNReal.measurable_ofReal.comp (kernel_cont ht z).measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_add_right_eq_self _ z]
  have hpoint (v : E d) :
      (ENNReal.ofReal (kernel t z (v+z))).toReal •
        Complex.exp ((inner ℝ (v+z) w : ℂ) * Complex.I) =
      Complex.exp (-b * (‖v‖:ℂ)^2 + Complex.I * (inner ℝ w v : ℂ)) / N *
        Complex.exp ((inner ℝ z w : ℂ) * Complex.I) := by
    rw [ENNReal.toReal_ofReal (kernel_pos ht _ _).le, Complex.real_smul,
      show kernel t z (v+z) = kernel t 0 v by simp [kernel], hk, inner_add_left,
      real_inner_comm w v, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_add, mul_comm Complex.I (inner ℝ w v : ℂ)]
    ring
  simp_rw [hpoint]
  rw [integral_mul_const, integral_div,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w,
    ← GaussianFourier.integral_cexp_neg_mul_sq_norm (V := E d) hb, hx,
    mul_div_right_comm _ _ N, hn, one_mul]

/-- The affine pushforward of the standard Gaussian and the normalized density
have the same characteristic function at every frequency. -/
theorem gaussian_eq (z : E d) (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    gaussian z s = EuclideanBallJN.PaperV2.gaussian z (2*s^2/d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht : 0 < 2*s^2/(d:ℝ) := by positivity
  letI := heat_probability z ht
  let r : ℝ := s / Real.sqrt d
  have hr : 0 < r := by unfold r; positivity
  have he : 2*s^2/(d:ℝ) = 2*r^2 := by
    rw [show r = s / Real.sqrt d from rfl,div_pow,Real.sq_sqrt hd'.le,mul_div_assoc]
  unfold gaussian
  letI := Measure.isFiniteMeasure_map (ProbabilityTheory.stdGaussian (E d))
    (fun x => z + (s / Real.sqrt d) • x)
  apply Measure.ext_of_charFun
  funext w
  have hmap : (ProbabilityTheory.stdGaussian (E d)).map (fun x => z + (s / Real.sqrt d) • x) =
      ((ProbabilityTheory.stdGaussian (E d)).map (fun x => r • x)).map (fun x => z + x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)] <;> rfl
  rw [hmap, charFun_map_const_add, charFun_map_smul, ProbabilityTheory.charFun_stdGaussian,
    heat_char z w ht, norm_smul, Real.norm_eq_abs, abs_of_pos hr, he]
  push_cast
  congr 2 <;> ring

/-- Conditioning on the identical open ball preserves the equality of laws. -/
theorem truncated_eq (z : E d) (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    truncatedGaussian z s = EuclideanBallJN.PaperV2.conditioned z s := by
  unfold truncatedGaussian EuclideanBallJN.PaperV2.conditioned
  rw [gaussian_eq z hd hs]

/-- Proposition 2.1, equation (2.1). Both bounds are independent of dimension and of
the bound on f. The parent contains the ball of radius 64s about z. -/
theorem interior_exponential_estimate :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ B₀ : Set (E d), IsBall B₀ →
      ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f B₀ →
      ∀ (z : E d) (s : ℝ), 0 < s → Metric.ball z (64 * s) ⊆ B₀ →
        (∀ u : ℝ, 0 < u →
          tail (truncatedGaussian z s) f (interiorMean f z s) u ≤ C * Real.exp (-c * u)) ∧
        (∫ x, |f x - interiorMean f z s| ∂(truncatedGaussian z s)) ≤ C := by
  refine ⟨1/1024, max (16 * Real.exp 16) 32768, 16, by norm_num, by positivity, by norm_num, ?_⟩
  intro d hd B hB f hb hf z s hs hsub
  obtain ⟨Q,rfl⟩ := realize hB
  obtain ⟨ht,hm⟩ := EuclideanBallJN.PaperV2.interior_conditional hd hs hsub
    (local_tests hf) hb.1 hb.2
  unfold interiorMean
  rw [truncated_eq z (by omega) hs]
  refine ⟨?_,hm.trans (le_max_right _ _)⟩
  intro u hu
  rw [show -(1/1024:ℝ) * u = -u/1024 by ring]
  exact (ht u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Subtract f_U inside U and set the result equal to zero outside U. -/
def centeredExtension (f : E d → ℝ) : E d → ℝ :=
  (unitBall d).indicator (fun x => f x - ballMean f (unitBall d))

/-- Lemma 2.2, equation (2.2), under the full Gaussian law. -/
theorem full_gaussian_oscillation :
    ∃ (A : ℝ) (d₀ : ℕ), 1 ≤ A ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f (unitBall d) →
      ∀ z : E d, ‖z‖ ≤ 1 / 2 → ∀ s : ℝ, 0 < s → s ≤ 1 / 64 →
        let g := centeredExtension f
        (∫ x, |g x - (∫ y, g y ∂(gaussian z s))| ∂(gaussian z s)) ≤ A := by
  refine ⟨32776,16,by norm_num,by norm_num,?_⟩
  intro d hd f hb hf z hz s hs hs'
  obtain ⟨M,hM⟩ := hb.2
  have he : centeredExtension f = EuclideanBallJN.PaperV2.centeredExtension f := by
    change (EuclideanBallJN.unitBall d).region.indicator
      (fun x => f x - ballMean f (EuclideanBallJN.unitBall d).region) = _
    rw [mean_eq] <;> rfl
  dsimp only
  rw [he,gaussian_eq z (by omega) hs]
  exact EuclideanBallJN.PaperV2.full_gaussian_oscillation hd hz hs hs'
    (local_tests (B := EuclideanBallJN.unitBall d) hf) hb.1 ⟨M, fun x _ => hM x⟩

/-- Lemma 3.1, equation (3.1), with δ(z) = 1 − ‖z‖ and m_* = m(0,1/128). -/
theorem compare_interior_means :
    ∃ (C₀ : ℝ) (d₀ : ℕ), 0 < C₀ ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f (unitBall d) →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ z : E d, η / 2 ≤ 1 - ‖z‖ →
        |interiorMean f z (η / 256) - interiorMean f 0 (1 / 128)| ≤
          C₀ * Real.sqrt d * Real.log (2 / η) := by
  refine ⟨1100000,16,by norm_num,by norm_num,?_⟩
  intro d hd f hb hf η hη hη' z hz
  unfold interiorMean
  rw [truncated_eq z (by omega) (by positivity), truncated_eq 0 (by omega) (by norm_num)]
  exact EuclideanBallJN.PaperV2.path_conditional_means hd
    (local_tests (B := EuclideanBallJN.unitBall d) hf) hb.1 hb.2 hη hη' hz

/-- Lemma 3.2, equation (3.6). Recenter an arbitrary real random variable at its
mean and recover the fixed prefactor with the stated explicit denominator. -/
theorem restore_prefactor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P) (μ a K S : ℝ)
    (hμ : (∫ x, X x ∂P) = μ) (hdev : (∫ x, |X x - μ| ∂P) ≤ 1)
    (hK : 1 ≤ K) (hS : 1 ≤ S)
    (htail : ∀ t : ℝ, 0 < t → tail P X a t ≤ K * Real.exp (-t / S)) :
    let T := 8 * S * Real.log (4 * K)
    let D := max (8 * S) (T / Real.log (2 * T))
    ∀ t : ℝ, 0 < t → tail P X μ t ≤ 2 * Real.exp (-t / D) := by
  subst μ
  dsimp only
  intro t ht
  exact EuclideanBallJN.PaperV2.prefactor_general hS hK hX hdev a htail t ht

/-- The unit ball has exactly the specified open region. -/
theorem unit_region (d : ℕ) : unitBall d = (EuclideanBallJN.unitBall d).region := rfl

/-- Quadratic membership for continuous witnesses on each finite ball. -/
theorem two_mem {F : E d → ℝ} (hF : Continuous F) (B : Ball d) :
    MemLp F (ENNReal.ofReal 2) (volume.restrict B.region) :=
  B.memLp_of_continuous hF

/-- Proposition 4.1. The local witness is bounded and nonnegative on the unit ball.
The probability concerns equality at the displayed height. -/
theorem local_level_set :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∃ F : E d → ℝ,
        (∃ M : ℝ, ∀ x ∈ unitBall d, 0 ≤ F x ∧ F x ≤ M) ∧
        LocalBound 2 C F (unitBall d) ∧ |ballMean F (unitBall d)| ≤ C ∧
        c / (d : ℝ) ^ 64 ≤ (uniform (unitBall d)).real
          {x | F x = (1 / 2 : ℝ) * Real.sqrt d * Real.log d} := by
  refine ⟨1/6,32,1048576,by norm_num,by norm_num,by norm_num,?_⟩
  intro d hd
  obtain ⟨F,hc,hr,hN,hm,he⟩ := EuclideanBallJN.PaperV2.plateau_local hd
  rw [unit_region]
  refine ⟨F,⟨_,fun x _ => hr x⟩,⟨two_mem hc _,?_⟩,?_,?_⟩
  · intro B hB hs
    obtain ⟨P,rfl⟩ := realize hB
    rw [osc_two]
    exact hN P hs
  · rw [mean_eq]
    exact hm
  · rw [prob_eq, div_div, show (1/2:ℝ)*Real.sqrt d*Real.log d =
        Real.sqrt d*Real.log d/2 by ring]
    exact he

/-- All properties of the global level-set witness in Proposition 5.1, with constants
c and C shared by the oscillation, mean and level-set estimates as in the paper. -/
def GlobalExample (c C : ℝ) (F : E d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x, 0 ≤ F x ∧ F x ≤ M) ∧
  GlobalBound 2 C F ∧ |ballMean F (unitBall d)| ≤ C ∧
  c / (Real.log d) ^ 2 ≤ (uniform (unitBall d)).real
    {x | F x = (1 / 2 : ℝ) * Real.log d - 2 * Real.log (Real.log d)}

/-- Convert a collection of quadratic tests on bundled balls. -/
theorem global_two {F : E d → ℝ} {C : ℝ} (hc : Continuous F)
    (hN : ∀ B : Ball d, osc .two B F ≤ C) : GlobalBound 2 C F := by
  intro S hS
  obtain ⟨B,rfl⟩ := realize hS
  refine ⟨two_mem hc B,?_⟩
  rw [osc_two]
  exact hN B

/-- Use the same continuous witness for the global plateau and the converse rate.
The stronger mean bound is retained for centering after normalization. -/
theorem global_witness :
    ∀ᶠ d : ℕ in atTop, ∃ F : E d → ℝ, Continuous F ∧
      (∀ B : Ball d, osc .two B F ≤ 256) ∧
      |mean (EuclideanBallJN.unitBall d) F| ≤ 24 ∧ GlobalExample (1/16384) 256 F := by
  filter_upwards [EuclideanBallJN.PaperV2.plateau_global] with d h
  obtain ⟨F,hc,hr,hN,hm,he⟩ := h
  refine ⟨F,hc,hN,hm,⟨_,hr⟩,global_two hc hN,?_,?_⟩
  · rw [unit_region,mean_eq]
    exact hm.trans (by norm_num)
  · rw [unit_region,prob_eq,show (1/2:ℝ) * Real.log d = Real.log d/2 by ring]
    have hh := div_le_div_of_nonneg_right
      (show (1:ℝ)/16384 ≤ 1/20 by norm_num) (sq_nonneg (Real.log d))
    rw [div_div (1:ℝ) 20] at hh
    exact hh.trans he

/-- Proposition 5.1. A bounded nonnegative whole-space example with a high level
of probability at least c/(log d)² in U. -/
theorem global_level_set :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∃ F : E d → ℝ, GlobalExample c C F := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp global_witness
  refine ⟨1/16384,256,max n 3,by norm_num,by norm_num,by omega,?_⟩
  intro d hd
  obtain ⟨F,_,_,_,hF⟩ := hn d (by omega)
  exact ⟨F,hF⟩

/-- A variable-prefactor bound with positive rate λ on every ball, for one function. -/
def RateBound (f : E d → ℝ) (A rate : ℝ) : Prop :=
  ∀ B : Set (E d), IsBall B → ∀ t : ℝ, 0 < t →
    ballTail f B t ≤ A * Real.exp (-rate * t)

/-- Bound the mean-normalized strict tail, retaining the two distinct exponential rates. -/
theorem rate_estimate (hd : 1 ≤ d) (f : E d → ℝ) (hf : GlobalBound 1 1 f) :
    (BoundedBorel f → RateBound f (4 * Real.sqrt d) (1/16384)) ∧
    RateBound f (4 * Real.sqrt d) ((1/16384)/2) := by
  have ht (B : Ball d) : space .whole .one B f ∧ seminorm .whole .one B f ≤ 1 := by
    refine ⟨?_, EuclideanBallJN.seminorm_unit_iff.mpr ?_⟩
    · intro P
      simpa [EuclideanBallJN.Moment.power] using (hf _ (isBall_region P)).1
    · intro P _
      rw [← osc_one]
      exact (hf _ (isBall_region P)).2
  constructor
  · intro hb S hS t hpos
    obtain ⟨B,rfl⟩ := realize hS
    rw [tail_eq, show -(1/16384:ℝ)*t = -t/16384 by ring]
    exact EuclideanBallJN.PositiveDimension.bounded_rateAll hd B f
      (ht B).1 (ht B).2 hb.2 t hpos
  · intro S hS t hpos
    obtain ⟨B,rfl⟩ := realize hS
    rw [tail_eq, show -((1/16384:ℝ)/2)*t = -t/32768 by ring]
    exact EuclideanBallJN.PositiveDimension.rate_upperAll hd B f
      (ht B).1 (ht B).2 t hpos

/-- A genuine one-sided deviation survives both rescaling and subtraction of the mean. -/
theorem normalized_plateau :
    ∀ᶠ d : ℕ in atTop, 4096 ≤ Real.log d ∧
      ∃ F : E d → ℝ, GlobalExample (1/16384) 256 F ∧
        let g : E d → ℝ := fun x => F x / 256
        GlobalBound 2 1 g ∧
        (1/16384 : ℝ) / (Real.log d)^2 ≤ (uniform (unitBall d)).real
          {x | 1/4096 * Real.log d < g x - ballMean g (unitBall d)} := by
  filter_upwards [global_witness, EuclideanBallJN.eventual_whole_params] with d h hw
  obtain ⟨F,hc,hN,hm,hF⟩ := h
  obtain ⟨n,δ,η,hp⟩ := hw
  let L := Real.log d
  have hL : 4096 ≤ L := hp.big
  have hpos : 0 < L := by linarith
  have hs : 64 ≤ Real.sqrt L :=
    (Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith)
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_self (Real.sqrt_nonneg L)
    rw [Real.log_sqrt hpos.le] at h
    linarith
  have hgap : L/8 < 1/2*L - 2*Real.log L - mean (EuclideanBallJN.unitBall d) F := by
    have h₁ := le_abs_self (mean (EuclideanBallJN.unitBall d) F)
    nlinarith only [hL,hm,h₁,hlog,Real.sq_sqrt hpos.le,
      mul_nonneg (Real.sqrt_nonneg L) (show 0 ≤ Real.sqrt L-16 by linarith)]
  refine ⟨hL,F,hF,?_,?_⟩
  · apply global_two (hc.div_const 256)
    intro B
    rw [show (fun x => F x / 256) = (fun x => (256:ℝ)⁻¹ * F x) by
          funext x; rw [div_eq_inv_mul],
        EuclideanBallJN.osc_two_scale B F (by norm_num)]
    linarith only [hN B]
  · have hlevel := hF.2.2.2
    rw [unit_region,prob_eq] at hlevel
    rw [unit_region,prob_eq,mean_eq]
    apply hlevel.trans
    apply EuclideanBallJN.Ball.prob_mono
    intro x hx
    change F x = 1/2*L - 2*Real.log L at hx
    change 1/4096*L < F x / 256 - mean (EuclideanBallJN.unitBall d) (fun y => F y / 256)
    rw [show (fun y => F y / 256) = (fun y => (256:ℝ)⁻¹ * F y) by
          funext y; rw [div_eq_inv_mul], EuclideanBallJN.mean_smul, hx]
    linarith only [hgap,hpos]

/-- Remark 5.2. The bounded Borel estimate has rate c and the general one rate c/2.
The converse includes a normalized global example and the lower bound on every
admissible prefactor at each fixed positive rate. -/
theorem variable_prefactor :
    ∃ (c C c₀ C₁ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < C₁ ∧ 3 ≤ d₀ ∧
      (∀ d : ℕ, 1 ≤ d → ∀ f : E d → ℝ, GlobalBound 1 1 f →
        (BoundedBorel f → RateBound f (C * Real.sqrt d) c) ∧
        RateBound f (C * Real.sqrt d) (c / 2)) ∧
      ∀ d : ℕ, d₀ ≤ d →
        (∃ F : E d → ℝ, GlobalExample c C₁ F ∧
          let g : E d → ℝ := fun x => F x / C₁
          GlobalBound 2 1 g ∧
          c / (Real.log d) ^ 2 ≤ (uniform (unitBall d)).real
            {x | c₀ * Real.log d < g x - ballMean g (unitBall d)}) ∧
        ∀ rate : ℝ, 0 < rate → ∀ A : ℝ,
          (∀ f : E d → ℝ, GlobalBound 2 1 f → RateBound f A rate) →
          c * Real.rpow (d : ℝ) (c₀ * rate) / (Real.log d) ^ 2 ≤ A := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp normalized_plateau
  refine ⟨1/16384,4,1/4096,256,max n 3,by norm_num,by norm_num,by norm_num,
    by norm_num,by omega,fun d hd => rate_estimate hd,?_⟩
  intro d hd
  obtain ⟨hL,hw⟩ := hn d (by omega)
  refine ⟨hw,?_⟩
  intro rate _ A hA
  obtain ⟨F,_,hg,ht⟩ := hw
  let g := fun x => F x / (256:ℝ)
  let t := (1/4096:ℝ)*Real.log d
  have htpos : 0 < t := by unfold t; linarith
  have hu : IsBall (unitBall d) := ⟨0,1,by norm_num,rfl⟩
  have hub := hA g hg _ hu t htpos
  have htail : (1/16384:ℝ) / (Real.log d)^2 ≤ A * Real.exp (-rate*t) := by
    apply ht.trans
    refine le_trans ?_ hub
    rw [unit_region,prob_eq]
    unfold ballTail tail
    rw [prob_eq]
    apply EuclideanBallJN.Ball.prob_mono
    intro x hx
    change t < g x - ballMean g (EuclideanBallJN.unitBall d).region at hx
    exact lt_of_lt_of_le hx (le_abs_self _)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [show -rate*t = -(Real.log d * (1/4096*rate)) by unfold t; ring,
    Real.exp_neg, ← div_eq_mul_inv] at htail
  have h := (le_div_iff₀ (Real.exp_pos _)).mp htail
  change (1/16384:ℝ) * (d:ℝ) ^ ((1/4096:ℝ)*rate) / (Real.log d)^2 ≤ A
  rw [Real.rpow_def_of_pos hd', mul_div_right_comm]
  exact h

end Q18

end
