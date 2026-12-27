module

public import EuclideanBallJN.Endpoint

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

def above (Q : Ball d) (f : Point d → ℝ) (a : ℝ) : Set (Point d) :=
  Q.region ∩ {x | a < f x}

def core (Q : Ball d) := closedBall Q.center (Q.radius / 8)

theorem core_sub (Q : Ball d) : core Q ⊆ Q.region :=
  closedBall_subset_ball (by linarith [Q.pos] : Q.radius/8 < Q.radius)

theorem above_meas (Q : Ball d) (hf : Measurable f) (a : ℝ) : MeasurableSet (above Q f a) :=
  Q.meas.inter (measurableSet_lt measurable_const hf)

theorem above_finite (Q : Ball d) (f : Point d → ℝ) (a : ℝ) : volume (above Q f a) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt Q.vfinite).ne

variable {K D : Set (Point d)} {τ ε a : ℝ}

/-- The comparison error is the same at every step, including the lateral
boundary contribution from the fixed target K. -/
theorem heat_iterate (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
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
      have h0 := heat_side hd hp hs1 hscale hy.ge hK hk
      change heat s y K - c * heat s y (above Q f a) - heat s y D - b ≤ 0
      unfold b
      linarith only [h0, hn s hp y, heat_nonneg hp y D, hε]
    · intro s hs0 hs1 y hy heq
      have hp := hτ.trans_le hs0
      change heat s y (above Q f a) = 1/2 at heq
      have hscl : d*s ≤ Q.radius^2/1024 :=
        (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg d)).trans hscale
      have hsep := heat_separation hd hf hp hscl hy (above_meas Q hm (a+512))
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

theorem heat_levels (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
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
  have h4 := heat_iterate hd hf hm hscale hK (hKE.trans inter_subset_left)
    (ne_top_of_le_ne_top hvO (measure_mono sdiff_subset)) hτ hε.le h3 j
    (hKE.trans hsub) hτT le_rfl (by rw [dist_self]; exact (half_pos Q.pos).le) hv
  have h5 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1/2:ℝ)^j)
  change (1/2:ℝ)^j < heat T Q.center E at hh
  unfold ε at h1 h2
  dsimp only [ε] at h4
  linarith only [h1,h2,h4,h5,hh]

end EuclideanBallJN
