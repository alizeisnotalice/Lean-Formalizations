module

public import R543.ActualANCTranslation

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R339.Actual
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- The exact reverse-doubling inequality from the manuscript, before a
larger ball contains the support. No atom/doubling shortcut. -/
def uniformlyPerfect {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X)(D β:ℝ):Prop :=
  ∀x:X,∀r > 0,¬μ.support ⊆ ball x (D*r) → 
    μ (ball x r) ≤ ENNReal.ofReal β*μ (ball x (D*r))

def supportSeparated {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X)(a:ℝ):Prop :=
  ∃x∈μ.support,∃y∈μ.support,a ≤ dist x y

def reverseExponent (D β:ℝ):ℝ := Real.log (1/β)/Real.log D

theorem reverseExponent_pos {D β:ℝ}(hD:1 < D)(hβ:0 < β)(hβ1:β < 1):
    0 < reverseExponent D β := by
  unfold reverseExponent
  exact div_pos (Real.log_pos ((one_lt_div₀ hβ).mpr (by simpa using hβ1))) (Real.log_pos hD)

/-- Every ball below the fixed diameter cutoff fails to contain the true
support, even at off-support centers. -/
theorem support_not_subset_small {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X){a r:ℝ}(hA:supportSeparated μ a)(hr:2*r ≤ a)(x:X):
    ¬μ.support ⊆ ball x r := by
  rintro h
  obtain ⟨y,hy,z,hz,hsep⟩:=hA
  have hyx:dist y x < r:=h hy
  have hzx:dist z x < r:=h hz
  have hh:=dist_triangle y x z
  rw [dist_comm x z] at hh
  linarith

theorem uniformlyPerfect_iterate {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X){D β a:ℝ}(hD:1 < D)(hUP:uniformlyPerfect μ D β)(hA:supportSeparated μ a)
    (x:X)(s:ℝ)(hs:0 < s):
    ∀n:ℕ,2*(D^n*s) ≤ a → 
      μ (ball x s) ≤ (ENNReal.ofReal β)^n*μ (ball x (D^n*s)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hpos:0 < D^n*s:=by positivity
    have hle:D^n*s ≤ D^(n+1)*s:=by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hD.le hpos.le]
    have hstep := hUP x (D^n*s) hpos
      (support_not_subset_small μ hA (show 2*(D*(D^n*s)) ≤ a by simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hn) x)
    have he : D*(D^n*s)=D^(n+1)*s:=by rw [pow_succ];ring
    rw [he] at hstep
    refine (ih (by linarith)).trans ?_
    calc
      _  ≤  (ENNReal.ofReal β)^n*(ENNReal.ofReal β*μ (ball x (D^(n+1)*s))) :=
        mul_le_mul_right hstep _
      _ = _ := by rw [pow_succ (ENNReal.ofReal β) n,mul_assoc]

/-- The exact logarithmic power with the one extra reverse-doubling
coefficient, derived from the true geometric scale chain. -/
theorem reverseScale_power {D β s r:ℝ}(hD:1 < D)(hβ:0 < β)(hβ1:β < 1)
    (hs:0 < s)(hsr:s ≤ r):
    ∃n:ℕ,D^n*s ≤ r∧β^n ≤ β⁻¹*(s/r)^(reverseExponent D β) := by
  have hr:0 < r:=hs.trans_le hsr
  have hD0:0 < D:=by linarith
  have hδ:=reverseExponent_pos hD hβ hβ1
  rcases eq_or_lt_of_le hsr with he|hlt
  · refine ⟨0,by simpa [he],?_⟩
    rw [he,div_self hr.ne',Real.one_rpow,pow_zero,mul_one]
    exact (one_le_inv₀ hβ).mpr hβ1.le
  obtain ⟨n,hn₁,hn₂⟩:=exists_power_bracket (inv_pos.mpr hD0)
      ((inv_lt_one₀ hD0).mpr hD) (div_pos hs hr) ((div_lt_one₀ hr).mpr hlt)
  have hE: D^n*s ≤ r := by
    rw [inv_pow,←one_div] at hn₂
    have h := (le_div_iff₀ (pow_pos hD0 n)).mp hn₂
    calc
      _ = (s/r*D^n)*r := by field_simp [hr.ne'] <;> ring
      _ ≤ 1*r := mul_le_mul_of_nonneg_right h hr.le
      _ = r := one_mul _
  refine ⟨n,hE,?_⟩
  have hBase : (D⁻¹)^(reverseExponent D β)=β := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD0),Real.log_inv]
    unfold reverseExponent
    rw [one_div,Real.log_inv]
    have hlog := (Real.log_pos hD).ne'
    have he : -Real.log D * (-Real.log β/Real.log D)=Real.log β := by
      field_simp [hlog] <;> ring
    rw [he,Real.exp_log hβ]
  have hPow := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hD0.le) (n+1))
    hn₁.le hδ.le
  rw [←Real.rpow_natCast (D⁻¹) (n+1),←Real.rpow_mul (inv_nonneg.mpr hD0.le),
      mul_comm ((n+1:ℕ):ℝ),Real.rpow_mul (inv_nonneg.mpr hD0.le),hBase,
      Real.rpow_natCast,pow_succ] at hPow
  calc
    _ = β⁻¹*(β^n*β) := by field_simp [hβ.ne'] <;> ring
    _  ≤  _ := mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr hβ.le)

theorem uniformlyPerfect_power {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X){D β a:ℝ}(hD:1 < D)(hβ:0 < β)(hβ1:β < 1)
    (hUP:uniformlyPerfect μ D β)(hA:supportSeparated μ a)
    (x:X){s r:ℝ}(hs:0 < s)(hsr:s ≤ r)(hr:2*r ≤ a):
    μ (ball x s) ≤ ENNReal.ofReal (β⁻¹*(s/r)^(reverseExponent D β))*μ (ball x r) := by
  obtain ⟨n,hn,hcoef⟩:=reverseScale_power hD hβ hβ1 hs hsr
  have hh:=uniformlyPerfect_iterate μ hD hUP hA x s hs n (by linarith)
  refine hh.trans ?_
  rw [←ENNReal.ofReal_pow hβ.le] 
  exact mul_le_mul_of_nonneg (ENNReal.ofReal_le_ofReal hcoef)
    (measure_mono (ball_subset_ball hn)) (by positivity) (by positivity)

theorem uniformlyPerfect_ball_small {X:Type*}[MetricSpace X][MeasurableSpace X]
    (μ:Measure X)[IsProbabilityMeasure μ]{D β a r₀:ℝ}(ha:0 < a)(hr₀:0 < r₀)(hcut:2*r₀ ≤ a)
    (hD:1 < D)(hβ:0 < β)(hβ1:β < 1)(hUP:uniformlyPerfect μ D β)(hA:supportSeparated μ a):
    ∀x:X,∀r > 0,r ≤ r₀ → 
      μ (ball x r) ≤ ENNReal.ofReal (β⁻¹*(r₀^(-(reverseExponent D β)))*r^(reverseExponent D β)) := by
  intro x r hr hrr
  refine (uniformlyPerfect_power μ hD hβ hβ1 hUP hA x hr hrr hcut).trans ?_
  have h := mul_le_of_le_one_right (show 0 ≤ ENNReal.ofReal (β⁻¹*(r/r₀)^(reverseExponent D β)) from bot_le) (show μ (ball x r₀) ≤ 1 from prob_le_one)
  refine h.trans_eq ?_
  congr 1
  rw [Real.div_rpow hr.le hr₀.le,Real.rpow_neg hr₀.le,div_eq_mul_inv]
  ring

/-- Quantitative one-dimensional interval condition used in the positive
extension and product perturbation. -/
def lineWideDecay (ν:Measure ℝ)(c r₀ C α:ℝ):Prop :=
  ∀b:ℝ,∀r > 0,r ≤ r₀ → ∀t > 0,t < 1 → 
    ν (ball b (t*r)) ≤ ENNReal.ofReal (C*t^α)*ν (ball b (c*r))

theorem uniformlyPerfect_line_decay (μ:Measure ℝ){D β a r₀:ℝ}
    (hcut:2*r₀ ≤ a)(hD:1 < D)(hβ:0 < β)(hβ1:β < 1)
    (hUP:uniformlyPerfect μ D β)(hA:supportSeparated μ a):
    lineWideDecay μ 1 r₀ β⁻¹ (reverseExponent D β) := by
  intro b r hr hrr t ht ht1
  have h := uniformlyPerfect_power μ hD hβ hβ1 hUP hA b (s:=t*r) (r:=r) (mul_pos ht hr)
    (by nlinarith) (by linarith)
  simpa [mul_div_cancel_right₀ _ hr.ne',one_mul] using h

end
end R543.Actual
