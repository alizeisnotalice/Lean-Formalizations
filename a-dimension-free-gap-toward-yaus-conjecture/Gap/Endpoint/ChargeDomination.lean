module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- If the amplitude is positive on the charge cutoff and uniformly positive on
the activated law, the signed local charge supplies the required positive
measure, up to its approximation error. The two inequalities are the
measure-domination and negative-part clauses of (M:26). -/
theorem localCharge_domination {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) {u η b f : Ω → ℝ} {c : ℝ}
    (hu : Measurable u) (hη : Measurable η) (hb : Measurable b)
    (hc : 0 ≤ c)
    (huBounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hηBounds : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hfPos : ∀ x, 0 < η x → 0 ≤ f x)
    (hactivation : ∀ x, 0 < u x → η x = 1 ∧ c ≤ f x) :
    let μ := τ.withDensity (fun x => ENNReal.ofReal (u x ^ 2))
    let ε := τ.withDensity (fun x => ENNReal.ofReal (η x * |b x - f x|))
    (ENNReal.ofReal c • μ ≤
      τ.withDensity (fun x => ENNReal.ofReal (max (η x * b x) 0)) + ε) ∧
    (∫⁻ x, ENNReal.ofReal (max (-(η x * b x)) 0) ∂τ) ≤ ε univ := by
  dsimp only
  constructor
  · have humeas : Measurable (fun x => ENNReal.ofReal (u x ^ 2)) :=
      (hu.pow_const 2).ennreal_ofReal
    have hposMeas : Measurable (fun x => ENNReal.ofReal (max (η x * b x) 0)) :=
      ((hη.mul hb).max measurable_const).ennreal_ofReal
    rw [← withDensity_smul _ humeas, ← withDensity_add_left hposMeas]
    apply withDensity_mono
    apply Eventually.of_forall
    intro x
    change ENNReal.ofReal c * ENNReal.ofReal (u x ^ 2) ≤
      ENNReal.ofReal (max (η x * b x) 0) + ENNReal.ofReal (η x * |b x - f x|)
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (le_max_right _ _)
      (mul_nonneg (hηBounds x).1 (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 0 < u x
    · have ha := hactivation x h
      have hu2 : u x ^ 2 ≤ 1 := by nlinarith [(huBounds x).2, (huBounds x).1]
      have hcb : c ≤ b x + |b x - f x| := by linarith [neg_le_abs (b x - f x), ha.2]
      calc
        c * u x ^ 2 ≤ c := mul_le_of_le_one_right hc hu2
        _ ≤ b x + |b x - f x| := hcb
        _ ≤ max (η x * b x) 0 + η x * |b x - f x| := by
          rw [ha.1, one_mul, one_mul]
          exact add_le_add_left (le_max_left (b x) (0 : ℝ)) _
    · have hz : u x = 0 := le_antisymm (not_lt.mp h) (huBounds x).1
      simp [hz, add_nonneg (le_max_right _ _) (mul_nonneg (hηBounds x).1 (abs_nonneg _))]
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply max_le
    · by_cases h : 0 < η x
      · have hh : -b x ≤ |b x - f x| := by
          linarith [hfPos x h, neg_le_abs (b x - f x)]
        calc
          -(η x * b x) = η x * (-b x) := by ring
          _ ≤ η x * |b x - f x| := mul_le_mul_of_nonneg_left hh (hηBounds x).1
      · have hz : η x = 0 := le_antisymm (not_lt.mp h) (hηBounds x).1
        simp [hz]
    · exact mul_nonneg (hηBounds x).1 (abs_nonneg _)

/-- An intermediate estimate for the error in (M:26). It applies on the
measure of triples `(i,t,x)` with the paper's weights already included, so
its mass bound is on the common activation supports as a whole. -/
theorem integral_abs_le_mass_add_square {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {err : Ω → ℝ}
    (herr : Integrable (fun x => |err x|) ν)
    (hsq : Integrable (fun x => err x ^ 2) ν) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, |err x| ∂ν ≤
      ε * (ν univ).toReal + (4 * ε)⁻¹ * ∫ x, err x ^ 2 ∂ν := by
  have hconst : Integrable (fun _ : Ω => ε) ν := integrable_const _
  have hpoint (x : Ω) : |err x| ≤ ε + (4 * ε)⁻¹ * err x ^ 2 := by
    have hmul : 0 < 4 * ε := by positivity
    have h : (4 * ε) * |err x| ≤ (4 * ε) * ε + err x ^ 2 := by
      nlinarith [sq_nonneg (|err x| - 2 * ε), sq_abs (err x)]
    have hh := (mul_le_mul_iff_right₀ hmul).1
      (show (4 * ε) * |err x| ≤
          (4 * ε) * (ε + (4 * ε)⁻¹ * err x ^ 2) by
        calc
          (4 * ε) * |err x| ≤ (4 * ε) * ε + err x ^ 2 := h
          _ = (4 * ε) * (ε + (4 * ε)⁻¹ * err x ^ 2) := by field_simp)
    exact hh
  refine (integral_mono herr (hconst.add (hsq.const_mul _)) hpoint).trans_eq ?_
  change (∫ x, ε + (4 * ε)⁻¹ * err x ^ 2 ∂ν) = _
  rw [integral_add hconst (hsq.const_mul _), integral_const, integral_const_mul]
  simp [Measure.real, smul_eq_mul, mul_comm]

/-- Bounded total mass converts the selected squared amplitude error to a
vanishing error mass. This uses the input limit before decreasing the
auxiliary tolerance. -/
theorem tendsto_integral_abs_of_tendsto_integral_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (ν n)]
    (err : ∀ n, Ω n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ n, (ν n univ).toReal ≤ M)
    (herr : ∀ n, Integrable (fun x => |err n x|) (ν n))
    (hsq : ∀ n, Integrable (fun x => err n x ^ 2) (ν n))
    (hlim : Tendsto (fun n => ∫ x, err n x ^ 2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |err n x| ∂ν n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : δ * M ≤ ε / 2 := by
    dsimp [δ]
    have hM1 : 0 < 2 * (M + 1) := by positivity
    apply (mul_le_mul_iff_right₀ hM1).1
    calc
      (2 * (M + 1)) * ((ε / (2 * (M + 1))) * M) = ε * M := by field_simp
      _ ≤ (2 * (M + 1)) * (ε / 2) := by nlinarith
  filter_upwards [hlim.eventually_lt_const
      (show (0 : ℝ) < 4 * δ * (ε / 2) by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h := integral_abs_le_mass_add_square (herr n) (hsq n) hδ
  have hδterm : δ * (ν n univ).toReal ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (hmass n) hδ.le).trans hδM
  have hterm : (4 * δ)⁻¹ * (∫ x, err n x ^ 2 ∂ν n) < ε / 2 := by
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ (by positivity : 0 < 4 * δ)).2 (by simpa [mul_comm] using hn)
  linarith

end YauGap.Endpoint
