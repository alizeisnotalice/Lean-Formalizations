module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace YauGap.Selection

/-- Entropy of a nonnegative density relative to probability volume. -/
noncomputable def entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

/-- Integrate the Ricci-one Fisher information estimate along the entropy
flow, using only endpoint continuity and the limit at infinity. -/
theorem entropy_le_half_fisher
    (ent fisher : ℝ → ℝ) {F₀ : ℝ} (hF₀ : 0 ≤ F₀)
    (hEnt : ContinuousOn ent (Ici 0))
    (hDeriv : ∀ t > 0, HasDerivAt ent (-fisher t) t)
    (hFisher : ∀ t > 0, fisher t ≤ Real.exp (-2*t) * F₀)
    (hLimit : Tendsto ent atTop (𝓝 0)) :
    ent 0 ≤ F₀/2 := by
  let corrected (t : ℝ) := ent t - (F₀/2) * Real.exp (-2*t)
  have hc : ContinuousOn corrected (Ici 0) :=
    hEnt.sub ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).continuousOn
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt corrected (Real.exp (-2*t) * F₀ - fisher t) t := by
    have he : HasDerivAt (fun v : ℝ => Real.exp (-2*v)) (Real.exp (-2*t)*(-2)) t := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-2*t)).comp t ((hasDerivAt_id t).const_mul (-2))
    have h := (hDeriv t ht).sub (he.const_mul (F₀/2))
    change HasDerivAt corrected (-fisher t - (F₀/2)*(Real.exp (-2*t)*(-2))) t at h
    convert h using 1
    ring
  have hmono : MonotoneOn corrected (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.mpr (hFisher t ht)
  have hEv : ∀ᶠ t : ℝ in atTop, ent 0 - F₀/2 ≤ ent t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hh := hmono (le_refl 0) ht ht
    have hrest : 0 ≤ (F₀/2) * Real.exp (-2*t) := by positivity
    dsimp only [corrected] at hh
    rw [mul_zero, Real.exp_zero, mul_one] at hh
    linarith only [hh, hrest]
  linarith only [ge_of_tendsto hLimit hEv]

/-- The Ricci-one hypercontractive exponent. -/
noncomputable def heatExponent (p₀ t : ℝ) : ℝ := 1 + (p₀-1)*Real.exp (2*t)

theorem heatExponent_pos {p₀ : ℝ} (hp₀ : 1 < p₀) (t : ℝ) : 0 < heatExponent p₀ t :=
  add_pos zero_lt_one (mul_pos (sub_pos.mpr hp₀) (Real.exp_pos _))

theorem hasDerivAt_heatExponent (p₀ t : ℝ) :
    HasDerivAt (heatExponent p₀) (2*(heatExponent p₀ t-1)) t := by
  have he : HasDerivAt (fun v : ℝ => Real.exp (2*v)) (Real.exp (2*t)*2) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (2*t)).comp t ((hasDerivAt_id t).const_mul 2)
  have h := (he.const_mul (p₀-1)).const_add 1
  change HasDerivAt (heatExponent p₀) ((p₀-1)*(Real.exp (2*t)*2)) t at h
  convert h using 1
  unfold heatExponent
  ring

/-- Differentiation of the logarithmic changing-`Lᵖ` norm. Here `mass` is
`∫ uᵖ`, `logMoment` is `∫ uᵖ log u`, and `gradientEnergy` is
`∫ u^(p-2) |du|²`, all at the fixed time. -/
theorem log_heat_norm_hasDerivAt {p₀ t : ℝ} (hp₀ : 1 < p₀)
    (mass : ℝ → ℝ) (hMass : 0 < mass t) (logMoment gradientEnergy : ℝ)
    (hDeriv : HasDerivAt mass
      (2*(heatExponent p₀ t-1)*logMoment -
        heatExponent p₀ t*(heatExponent p₀ t-1)*gradientEnergy) t) :
    let p := heatExponent p₀ t
    HasDerivAt (fun r => Real.log (mass r) / heatExponent p₀ r)
      (2*(p-1)*(p*logMoment-mass t*Real.log (mass t))/(p^2*mass t) -
        (p-1)*gradientEnergy/mass t) t := by
  let p := heatExponent p₀ t
  have hp : p ≠ 0 := (heatExponent_pos hp₀ t).ne'
  have hD := (hDeriv.log hMass.ne').div (hasDerivAt_heatExponent p₀ t) hp
  change HasDerivAt (fun r => Real.log (mass r) / heatExponent p₀ r) _ t
  convert hD using 1
  change 2*(p-1)*(p*logMoment-mass t*Real.log (mass t))/(p^2*mass t) -
      (p-1)*gradientEnergy/mass t =
    ((2*(p-1)*logMoment-p*(p-1)*gradientEnergy)/mass t*p -
      Real.log (mass t)*(2*(p-1)))/p^2
  field_simp [hp, hMass.ne']
  ring

/-- The scalar Gross argument with the exact Ricci-one exponent and without
discretizing time. The moment identity and logarithmic Sobolev estimate are
the two inputs supplied by the heat equation on the underlying space. -/
theorem heat_norm_le_of_log_sobolev {p₀ : ℝ} (hp₀ : 1 < p₀)
    (mass logMoment gradientEnergy : ℝ → ℝ)
    (hMass : ∀ t ≥ 0, 0 < mass t) (hContinuous : ContinuousOn mass (Ici 0))
    (hDeriv : ∀ t > 0, HasDerivAt mass
      (2*(heatExponent p₀ t-1)*logMoment t -
        heatExponent p₀ t*(heatExponent p₀ t-1)*gradientEnergy t) t)
    (hSobolev : ∀ t > 0, let p := heatExponent p₀ t
      p*logMoment t - mass t*Real.log (mass t) ≤ (p^2/2)*gradientEnergy t) :
    ∀ t ≥ 0, mass t ^ (heatExponent p₀ t)⁻¹ ≤ mass 0 ^ p₀⁻¹ := by
  let f (t : ℝ) := Real.log (mass t) / heatExponent p₀ t
  let slope (t : ℝ) := let p := heatExponent p₀ t
    2*(p-1)*(p*logMoment t-mass t*Real.log (mass t))/(p^2*mass t) -
      (p-1)*gradientEnergy t/mass t
  have hF : ContinuousOn f (Ici 0) :=
    (hContinuous.log (fun t ht => (hMass t ht).ne')).div
      (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_heatExponent p₀ t).continuousAt)).continuousOn
      (fun t _ => (heatExponent_pos hp₀ t).ne')
  have hSlope (t : ℝ) (ht : 0 < t) : slope t ≤ 0 := by
    let p := heatExponent p₀ t
    have hp : 0 < p := heatExponent_pos hp₀ t
    have hp₁ : 0 ≤ p-1 := by
      dsimp [p, heatExponent]
      linarith only [mul_nonneg (sub_nonneg.mpr hp₀.le) (Real.exp_pos (2*t)).le]
    have hMass₀ := hMass t ht.le
    have hUpper : 2*(p-1)*(p*logMoment t-mass t*Real.log (mass t)) ≤
        2*(p-1)*((p^2/2)*gradientEnergy t) :=
      mul_le_mul_of_nonneg_left (hSobolev t ht) (by positivity)
    change 2*(p-1)*(p*logMoment t-mass t*Real.log (mass t))/(p^2*mass t) -
      (p-1)*gradientEnergy t/mass t ≤ 0
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hp) hMass₀)).2
    convert hUpper using 1
    field_simp [hMass₀.ne']
  have hAnti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hF
    · intro t ht
      rw [interior_Ici] at ht
      exact (log_heat_norm_hasDerivAt hp₀ mass (hMass t (le_of_lt ht)) _ _
        (hDeriv t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hSlope t ht
  intro t ht
  rw [Real.rpow_def_of_pos (hMass t ht), Real.rpow_def_of_pos (hMass 0 (le_refl 0))]
  apply Real.exp_le_exp.mpr
  have h := hAnti (le_refl 0) ht ht
  dsimp only [f] at h
  have hZero : heatExponent p₀ 0 = p₀ := by simp [heatExponent]
  rw [hZero] at h
  simpa only [div_eq_mul_inv] using h

end YauGap.Selection
