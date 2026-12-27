module

public import EuclideanBallJN.Prefactor

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

/-- Smoothing may leave a polynomial prefactor and an auxiliary center. -/
def RoughTail (Q : Ball d) (f : Point d → ℝ) (S : ℝ) : Prop :=
  ∃ a : ℝ, ∀ u : ℝ, 0 < u →
    Q.prob {x | u < |f x - a|} ≤ (d : ℝ)^2 * exp (-u/S)

theorem log_dim (hd : 16 ≤ d) : 2 ≤ log (d : ℝ) := by
  have h : (2:ℝ)^4 ≤ d := by norm_num; exact_mod_cast hd
  apply le_trans _ (Real.log_le_log (by norm_num) h)
  rw [Real.log_pow]
  norm_num
  linarith [half_le_log_two]

theorem localRate_ge (hd : 16 ≤ d) : 1 ≤ localRate d :=
  Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))

theorem loglog_pos (hd : 16 ≤ d) : 0 < log (log (d : ℝ)) :=
  Real.log_pos (by linarith [log_dim hd])

theorem globalRate_ge (hd : 16 ≤ d) : 1 ≤ globalRate d :=
  (one_le_div (loglog_pos hd)).mpr (Real.log_le_self (by linarith [log_dim hd]))

theorem fixed_local {C : ℝ} (hd : 16 ≤ d) (hC : 1 ≤ C)
    (hi : Integrable f (volume.restrict Q.region)) (h : osc .one Q f ≤ 1)
    (ha : RoughTail Q f (C * localRate d)) (t : ℝ) (ht : 0 < t) :
    tail Q f t ≤ 2 * exp (-t / (32*C * localRate d)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr := localRate_ge hd
  have hs : 1 ≤ C * localRate d := one_le_mul_of_one_le_of_one_le hC hr
  have hl := log_dim hd
  obtain ⟨a, haux⟩ := ha
  refine fixed_prefactor (T := 16 * (C * localRate d) * log (d : ℝ))
    hs (by positivity) (by nlinarith) ?_ ?_ hi h a haux t ht
  · rw [Real.log_pow]; norm_num; linarith
  · have hbase : localRate d ≤ 2 * (16 * (C * localRate d) * log (d : ℝ)) := by
      have h' : localRate d ≤ C * localRate d := by nlinarith
      nlinarith
    have hlower := Real.log_le_log (by linarith : 0 < localRate d) hbase
    rw [localRate, Real.log_sqrt hd'.le] at hlower
    calc
      _ = (32*C * localRate d) * (log d / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by nlinarith)

theorem fixed_global {C : ℝ} (hd : 16 ≤ d) (hC : 1 ≤ C)
    (hi : Integrable f (volume.restrict Q.region)) (h : osc .one Q f ≤ 1)
    (ha : RoughTail Q f C) (t : ℝ) (ht : 0 < t) :
    tail Q f t ≤ 2 * exp (-t / (32*C * globalRate d)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr := globalRate_ge hd
  have hl := log_dim hd
  obtain ⟨a, haux⟩ := ha
  refine fixed_prefactor (T := 16 * C * log (d : ℝ))
    hC (by positivity) (by nlinarith) ?_ ?_ hi h a haux t ht
  · rw [Real.log_pow]; norm_num; linarith
  · have hbase : log (d : ℝ) ≤ 2 * (16 * C * log (d : ℝ)) := by nlinarith
    have hlower := Real.log_le_log (by linarith : 0 < log (d : ℝ)) hbase
    calc
      _ ≤ 32*C * log (d : ℝ) := by nlinarith
      _ = 32*C * globalRate d * log (log d) := by
        unfold globalRate
        field_simp [(loglog_pos hd).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by nlinarith)

end EuclideanBallJN
