module

public import EuclideanBallJN.Rates
public import EuclideanBallJN.Truncate

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

open Filter

def rateFor (s : Domain) : ℕ → ℝ :=
  match s with
  | .parent => localRate
  | .whole => globalRate

def cost (s : Domain) (d : ℕ) : ℝ :=
  match s with
  | .parent => log d
  | .whole => log (log d)

def roughScale (s : Domain) (C : ℝ) (d : ℕ) : ℝ :=
  match s with
  | .parent => C * localRate d
  | .whole => C

theorem rateFor_ge (s : Domain) (hd : 16 ≤ d) : 1 ≤ rateFor s d := by
  cases s
  · exact localRate_ge hd
  · exact globalRate_ge hd

theorem cost_ge (s : Domain) (hd : 16 ≤ d) : log 2 ≤ cost s d := by
  cases s
  · exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ d by omega))
  · exact Real.log_le_log (by norm_num) (log_dim hd)

theorem cost_pos (s : Domain) (hd : 16 ≤ d) : 0 < cost s d :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (cost_ge s hd)

/-- An auxiliary tail about some center, with prefactor d² for bounded inputs. -/
def RoughUpper (s : Domain) (C : ℝ) (d : ℕ) : Prop :=
  ∀ (Q : Ball d) (f : Point d → ℝ), space s .one Q f → seminorm s .one Q f ≤ 1 →
    (∃ M : ℝ, ∀ x, |f x| ≤ M) → RoughTail Q f (roughScale s C d)

/-- Data to be supplied by the two geometric examples. -/
def HighSet (s : Domain) (A K : ℝ) (d : ℕ) : Prop :=
  ∃ (Q : Ball d) (f : Point d → ℝ) (H : ℝ) (E : Set (Point d)),
    space s .two Q f ∧ (∀ B, tests s Q B → osc .two B f ≤ K) ∧
    |mean Q f| ≤ H / 4 ∧ (∀ x ∈ E, f x = H) ∧
    rateFor s d * cost s d ≤ 4 * H ∧ exp (-(A * cost s d)) ≤ Q.prob E

theorem RoughUpper.admissible {C : ℝ} (hd : 16 ≤ d) (hC : 1 ≤ C)
    (upper : RoughUpper s C d) : Admissible s .one d (64*C * rateFor s d) := by
  rw [show 64*C * rateFor s d = 2 * (32*C * rateFor s d) by ring]
  apply BoundedTest.extend
  intro Q f hf hn hb t ht
  have hi := hf.integrable
  have hm := seminorm_unit_iff.mp hn Q (tested_self _ _)
  have ha := upper Q f hf hn hb
  cases s
  · exact fixed_local hd hC hi hm ha t ht
  · exact fixed_global hd hC hi hm ha t ht

theorem HighSet.lower {A K : ℝ} (hd : 16 ≤ d) (hK : 0 < K)
    (hA : 0 < A) (lower : HighSet s A K d) :
    ENNReal.ofReal ((1 / (8*K*(1+A))) * rateFor s d) ≤ best s .two d := by
  obtain ⟨Q, f, H, E, hf, hn, hm, he, hh, hb⟩ := lower
  have hc := cost_pos s hd
  have hr : 0 < rateFor s d := lt_of_lt_of_le zero_lt_one (rateFor_ge s hd)
  have hH : 0 < H := by linarith [mul_pos hr hc]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (lower_of_plateau hK hH (Real.exp_pos _) hf hn hm hb he)
  rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add]
  have hl : 0 < log 2 + A * cost s d := by
    linarith [half_le_log_two, mul_pos hA hc]
  have hu : log 2 + A * cost s d ≤ (1+A) * cost s d := by
    linarith [cost_ge s hd]
  apply (le_div_iff₀ hl).2
  calc
    _ ≤ 1 / (8*K*(1+A)) * rateFor s d * ((1+A) * cost s d) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = rateFor s d * cost s d / (8*K) := by field_simp
    _ ≤ 4 * H / (8*K) := div_le_div_of_nonneg_right hh (by positivity)
    _ = H / (2*K) := by ring

/-- Conditional assembly. Both analytic inputs are explicit premises. -/
theorem orders_of_estimates {C K A : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hA : 0 < A)
    (upper : ∀ᶠ d in atTop, RoughUpper s C d)
    (lower : ∀ᶠ d in atTop, HighSet s A K d) :
    SharpOrder s .one (rateFor s) ∧ SharpOrder s .two (rateFor s) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((eventually_ge_atTop 16).and (upper.and lower))
  have hK' : 0 < K := by linarith
  have hc : 0 < 1 / (8*K*(1+A)) := by positivity
  have hcC : 1 / (8*K*(1+A)) ≤ 64*C := by
    apply le_trans _ (by linarith : (1:ℝ) ≤ 64*C)
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  exact sharp_orders (n := n) hc hcC
    (fun d hd => zero_lt_one.trans_le (rateFor_ge s (hn d hd).1))
    (fun d hd => (hn d hd).2.2.lower (hn d hd).1 hK' hA)
    (fun d hd => (hn d hd).2.1.admissible (hn d hd).1 hC)

end EuclideanBallJN
