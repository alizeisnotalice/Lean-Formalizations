module

public import EuclideanBallJN.Overlap

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real
open Real

namespace EuclideanBallJN

variable {d : ℕ} {Q B : Ball d} {f : Point d → ℝ}

def heatTime (d : ℕ) (r : ℝ) := r^2 / (1024*d:ℝ)

def shrink (d : ℕ) := 1 - 1 / (64 * √(d:ℝ))

variable {r q a : ℝ} {v x : Point d}

theorem dim_pos (hd : 16 ≤ d) : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)

theorem heatTime_pos (hd : 16 ≤ d) (hr : 0 < r) : 0 < heatTime d r := by
  have := dim_pos hd
  unfold heatTime
  positivity

theorem heatTime_scale (hd : 16 ≤ d) (r : ℝ) : (d:ℝ)*heatTime d r = r^2/1024 := by
  have := dim_pos hd
  unfold heatTime
  field_simp

theorem shrink_pos (hd : 16 ≤ d) : 0 < shrink d := by
  have h : 1 ≤ √(d:ℝ) := localRate_ge hd
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem shrink_lt (hd : 16 ≤ d) : shrink d < 1 := by
  have := dim_pos hd
  exact sub_lt_self _ (by positivity)

theorem shrink_square (hd : 16 ≤ d) : (d:ℝ) * (1-shrink d)^2 = 1/4096 := by
  have h := dim_pos hd
  rw [shrink, sub_sub_cancel, div_pow, mul_pow, sq_sqrt h.le]
  field_simp
  norm_num

theorem scale_overlap (hd : 16 ≤ d) (hr : 0 < r) :
    1/2 ≤ (2*√(heatTime d r * heatTime d (r*shrink d)) /
      (heatTime d r + heatTime d (r*shrink d)))^d := by
  let s := heatTime d r
  let q := shrink d
  have hs : 0 < s := heatTime_pos hd hr
  have hq : 0 < q := shrink_pos hd
  have ht : heatTime d (r*shrink d) = s*q^2 := by
    unfold s q heatTime
    ring
  have h1 : 2*√(s * (s*q^2)) / (s+s*q^2) = 2*q / (1+q^2) := by
    rw [show s * (s*q^2) = (s*q)^2 by ring, sqrt_sq (mul_pos hs hq).le]
    field_simp
  rw [ht, h1]
  have hp : 0 ≤ 2*q / (1+q^2) := by positivity
  have h2 := one_add_mul_le_pow (show -2 ≤ 2*q / (1+q^2) - 1 by linarith) d
  rw [add_sub_cancel] at h2
  refine le_trans ?_ h2
  rw [show 2*q / (1+q^2) - 1 = -((1-q)^2)/(1+q^2) by field_simp; ring,
    ← mul_div_assoc, mul_neg, show (d:ℝ)*(1-q)^2 = 1/4096 from shrink_square hd]
  have h3 : -(1/4096:ℝ)/(1+q^2) ≥ -1/2 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [sq_nonneg q])
  linarith

def place (v : Point d) (r : ℝ) := (1-r) • v

theorem place_norm (hv : ‖v‖ ≤ 1) (hr : r ≤ 1) : ‖place v r‖ ≤ 1-r := by
  rw [place, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hr) hv

theorem place_step (hd : 16 ≤ d) (hr : 0 < r) (hv : ‖v‖ ≤ 1) :
    ‖place v (r*shrink d) - place v r‖^2 ≤
      (heatTime d r + heatTime d (r*shrink d))/2 := by
  have h0 := dim_pos hd
  have h1 := sub_pos.mpr (shrink_lt hd)
  rw [place, place, ← sub_smul, show 1-r*shrink d-(1-r) = r*(1-shrink d) by ring,
    norm_smul, Real.norm_of_nonneg (mul_pos hr h1).le]
  refine (pow_le_pow_left₀ (mul_nonneg (mul_pos hr h1).le (norm_nonneg _))
    (mul_le_of_le_one_right (mul_pos hr h1).le hv) 2).trans ?_
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ h0
  have hh := congrArg (fun w => r^2 * w) (shrink_square hd)
  linarith only [hh, heatTime_scale hd r, sq_nonneg r,
    mul_pos h0 (heatTime_pos hd (mul_pos hr (shrink_pos hd)))]

theorem unit_sub_osc (hd : 16 ≤ d) (hf : OscOn (unitBall d) f) (hr : 0 < r)
    (hx : ‖x‖ ≤ 1-r) : OscOn ⟨x,r,hr⟩ f := by
  have : NeZero d := ⟨by omega⟩
  let B : Ball d := ⟨x,r,hr⟩
  have h : B.region ⊆ (unitBall d).region := B.sub_unit.mpr (show r + ‖x‖ ≤ 1 by linarith)
  exact fun P hp => hf P (hp.trans h)

theorem placed_concentration (hd : 16 ≤ d) (hf : OscOn (unitBall d) f) (hm : Measurable f)
    (hv : ‖v‖ ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (ha : NearMedian (heatTime d r) (place v r) f a) :
    heat (heatTime d r) (place v r) {z | 4097 < |f z - a|} ≤ 1/32 :=
  median_concentration hd (unit_sub_osc hd hf hr (place_norm hv hr')) hm (heatTime_pos hd hr)
    (heatTime_scale hd r).le ha

theorem median_chain (hd : 16 ≤ d) (hf : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ z, |f z| ≤ M) (ha : NearMedian (heatTime d 1) 0 f a)
    (hv : ‖v‖ ≤ 1) (j : ℕ) :
    ∃ b, NearMedian (heatTime d (shrink d ^ j)) (place v (shrink d ^ j)) f b ∧
      |a-b| ≤ 8194 * j := by
  have hq := shrink_pos hd
  have hq' := (shrink_lt hd).le
  induction j with
  | zero => exact ⟨a, by simpa [place] using ha, by simp⟩
  | succ j ih =>
    obtain ⟨b,hb0,hb1⟩ := ih
    have hr := pow_pos hq j
    have hr' := pow_le_one₀ hq.le hq' (n := j)
    have hr2 := mul_pos hr hq
    have hr2' := (mul_le_of_le_one_right hr.le hq').trans hr'
    rw [pow_succ]
    obtain ⟨c,hc⟩ := median_exists (heatTime_pos hd hr2) (place v (shrink d ^ j * shrink d)) hm hb
    have hh := close_medians (heatTime_pos hd hr) (heatTime_pos hd hr2) hm
      (place_step hd hr hv) (scale_overlap hd hr)
      (placed_concentration hd hf hm hv hr hr' hb0)
      (placed_concentration hd hf hm hv hr2 hr2' hc)
    refine ⟨c,hc,(abs_sub_le a b c).trans ?_⟩
    push_cast
    linarith

end EuclideanBallJN
