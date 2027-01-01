module

public import Gap.Moving.ScalarMollification
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace YauGap.Moving

def posPow (k : ℕ) (x : ℝ) : ℝ := (max x 0)^k

theorem continuous_posPow (k : ℕ) : Continuous (posPow k) :=
  (continuous_id.max continuous_const).pow k

theorem hasDerivAt_posPow {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (posPow k) ((k : ℝ) * posPow (k-1) x) x := by
  have hne : k ≠ 0 := by omega
  have hne' : k-1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [posPow, max_eq_right h.le, zero_pow hne', mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [posPow, max_eq_right hy.le, hne]
  · rw [posPow, max_self, zero_pow hne', mul_zero, hasDerivAt_iff_tendsto_slope_left_right]
    have hz : posPow k 0 = 0 := by simp [posPow, hne]
    constructor
    · have he := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).tendsto_slope.mono_left
        (nhdsWithin_mono _ (fun _ h => ne_of_lt h) : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ))
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      change y < 0 at hy
      rw [slope_def_field, slope_def_field, hz, posPow, max_eq_right hy.le, zero_pow hne]
    · have hp : HasDerivAt (fun y : ℝ => y^k) 0 0 := by
        simpa only [zero_pow hne', mul_zero] using hasDerivAt_pow k (0 : ℝ)
      have he := hp.tendsto_slope.mono_left
        (nhdsWithin_mono _ (fun _ h => ne_of_gt h) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ))
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      change 0 < y at hy
      rw [slope_def_field, slope_def_field, hz, posPow, max_eq_left hy.le, zero_pow hne]
  · rw [posPow, max_eq_left h.le]
    apply (hasDerivAt_pow k x).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    rw [posPow, max_eq_left hy.le]

theorem contDiff_one_posPow {k : ℕ} (hk : 2 ≤ k) :
    ContDiff ℝ 1 (posPow k) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_posPow hk x).differentiableAt, by simp, ?_⟩
  have he : deriv (posPow k) = (fun x => (k : ℝ) * posPow (k-1) x) :=
    funext fun x => (hasDerivAt_posPow hk x).deriv
  rw [he, contDiff_zero]
  exact continuous_const.mul (continuous_posPow _)

theorem contDiff_two_posPow {k : ℕ} (hk : 3 ≤ k) :
    ContDiff ℝ 2 (posPow k) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv]
  have hk' : 2 ≤ k := by omega
  refine ⟨fun x => (hasDerivAt_posPow hk' x).differentiableAt, by simp, ?_⟩
  have he : deriv (posPow k) = (fun x => (k : ℝ) * posPow (k-1) x) :=
    funext fun x => (hasDerivAt_posPow hk' x).deriv
  rw [he]
  exact contDiff_const.mul (contDiff_one_posPow (show 2 ≤ k-1 by omega))

/-- A compactly supported C² extension of the positive quartic on a range
bounded above by B. -/
def cappedQuartic (b B x : ℝ) : ℝ := posPow 4 (x-b) * (1 - Real.smoothTransition (x-B))

theorem cappedQuartic_contDiff (b B : ℝ) : ContDiff ℝ 2 (cappedQuartic b B) := by
  have hP : ContDiff ℝ 2 (fun x : ℝ => posPow 4 (x-b)) :=
    (contDiff_two_posPow (by decide)).comp (contDiff_id.sub contDiff_const)
  have hT : ContDiff ℝ 2 (fun x : ℝ => Real.smoothTransition (x-B)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hP.mul (contDiff_const.sub hT)

theorem cappedQuartic_support (b B : ℝ) : HasCompactSupport (cappedQuartic b B) := by
  refine (isCompact_Icc (a := b) (b := B+1)).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! h
  have hz : cappedQuartic b B x = 0 := by
    change ¬(b ≤ x ∧ x ≤ B+1) at h
    rcases not_and_or.mp h with hn | hn
    · simp [cappedQuartic, posPow, max_eq_right (sub_nonpos.mpr (le_of_not_ge hn))]
    · have hh : 1 ≤ x-B := by linarith [lt_of_not_ge hn]
      simp [cappedQuartic, Real.smoothTransition.one_of_one_le hh]
  exact hx hz

theorem cappedQuartic_eq {b B x : ℝ} (hx : x ≤ B) :
    cappedQuartic b B x = posPow 4 (x-b) := by
  simp [cappedQuartic, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem cappedQuartic_jet_eq {b B x : ℝ} (hx : x < B) :
    cappedQuartic b B x = posPow 4 (x-b) ∧
      deriv (cappedQuartic b B) x = 4 * posPow 3 (x-b) ∧
      deriv (deriv (cappedQuartic b B)) x = 12 * posPow 2 (x-b) := by
  have hsub (y : ℝ) : HasDerivAt (fun z : ℝ => z-b) 1 y := (hasDerivAt_id y).sub_const b
  have hQ (y : ℝ) (hy : y < B) :
      HasDerivAt (cappedQuartic b B) (4 * posPow 3 (y-b)) y := by
    have hd := (hasDerivAt_posPow (k := 4) (by decide) (y-b)).comp y (hsub y)
    apply HasDerivAt.congr_of_eventuallyEq (f := posPow 4 ∘ (fun z : ℝ => z-b))
      (show HasDerivAt _ (4 * posPow 3 (y-b)) y by simpa only [Nat.cast_ofNat, mul_one] using hd)
    exact (eventually_lt_nhds hy).mono fun z hz => cappedQuartic_eq hz.le
  refine ⟨cappedQuartic_eq hx.le, (hQ x hx).deriv, ?_⟩
  apply HasDerivAt.deriv
  have he := ((hasDerivAt_posPow (k := 3) (by decide) (x-b)).comp x (hsub x)).const_mul (4 : ℝ)
  have he' : HasDerivAt (fun z => 4 * posPow 3 (z-b)) (12 * posPow 2 (x-b)) x := by
    simpa only [Function.comp_apply, Nat.cast_ofNat, mul_one, ← mul_assoc,
      show (4 : ℝ)*3 = 12 by norm_num] using he
  exact he'.congr_of_eventuallyEq ((eventually_lt_nhds hx).mono fun z hz => (hQ z hz).deriv)

end YauGap.Moving
