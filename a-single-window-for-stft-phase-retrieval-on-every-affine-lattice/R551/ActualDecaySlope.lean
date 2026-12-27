module
public import R551.ActualRayLimits
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set

def radialDecay (s : ℝ) : ℝ := Real.sqrt s + s*(1-Real.cos (Real.log s))

def radialSlope (s : ℝ) : ℝ :=
  1/(2*Real.sqrt s)+1-Real.cos (Real.log s)+Real.sin (Real.log s)

def slopeAngle (θ : ℝ) : ℝ := 1-Real.cos θ+Real.sin θ

theorem radialDecay_hasDeriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt radialDecay (radialSlope s) s := by
  unfold radialDecay radialSlope
  have hc := (Real.hasDerivAt_cos (Real.log s)).comp s (Real.hasDerivAt_log hs.ne')
  have hd := (Real.hasDerivAt_sqrt hs.ne').add
    ((hasDerivAt_id s).mul ((hasDerivAt_const s (1:ℝ)).sub hc))
  convert hd using 1
  · ext y
    simp [Function.comp_def]
    <;> ring
  · simp [Function.comp_def]
    field_simp
    <;> ring

theorem radialDecay_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radialDecay s := by
  unfold radialDecay
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hs (sub_nonneg.mpr (Real.cos_le_one _)))

theorem decay_eq_radial {d : ℕ} (x : Space d) : decay x = radialDecay (radius x) := rfl

theorem radialDecay_slope_between {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    ∃ q ∈ Icc (min s u) (max s u), radialDecay s-radialDecay u = radialSlope q*(s-u) := by
  have mvt {a b : ℝ} (hab : a < b) (ha : 0<a) :
      ∃ q ∈ Ioo a b, radialDecay b-radialDecay a=radialSlope q*(b-a) := by
    obtain ⟨q,hq,h⟩ := exists_deriv_eq_slope radialDecay hab
      (fun y hy => (radialDecay_hasDeriv (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (radialDecay_hasDeriv (ha.trans hy.1)).differentiableAt.differentiableWithinAt)
    refine ⟨q,hq,?_⟩
    rw [(radialDecay_hasDeriv (ha.trans hq.1)).deriv] at h
    exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm
  rcases lt_trichotomy s u with h|rfl|h
  · obtain ⟨q,hq,he⟩ := mvt h hs
    refine ⟨q,by simpa [min_eq_left h.le,max_eq_right h.le] using ⟨hq.1.le,hq.2.le⟩,?_⟩
    linarith
  · exact ⟨s,by simp,by simp⟩
  · obtain ⟨q,hq,he⟩ := mvt h hu
    exact ⟨q,by simpa [min_eq_right h.le,max_eq_left h.le] using ⟨hq.1.le,hq.2.le⟩,he⟩

theorem abs_log_sub_bound {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    |Real.log a-Real.log b| ≤ |a-b| / min a b := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b,min_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hab)),
    abs_of_nonneg (sub_nonneg.mpr hab),min_eq_right hab,←Real.log_div ha.ne' hb.ne']
  calc Real.log (a/b) ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = _ := by field_simp

theorem radialSlope_periodic (q : ℝ) (k : ℕ) :
    radialSlope q = 1/(2*Real.sqrt q) + slopeAngle (Real.log q-2*Real.pi*k) := by
  have he : Real.log q = Real.log q-2*Real.pi*k+(k:ℝ)*(2*Real.pi) := by ring
  unfold radialSlope slopeAngle
  conv_lhs => rw [he]
  rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  ring

theorem slopeAngle_small {θ a : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/100)
    (ha : |a| ≤ 4*θ) : |slopeAngle a| ≤ 5*θ := by
  have hcos : 0 ≤ 1-Real.cos a := sub_nonneg.mpr (Real.cos_le_one _)
  have hcos' : 1-Real.cos a ≤ a^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=a)]
  have hs := Real.abs_sin_le_abs (x:=a)
  have hsq : a^2 ≤ (4*θ)^2 := by
    rw [←sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  unfold slopeAngle
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hcos]
  nlinarith

end R551
