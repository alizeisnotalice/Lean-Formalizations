module

public import Gap.Moving.RoundPotential

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology ENNReal

namespace YauGap.Moving

/-- The identity on almost-everywhere representatives gives an equivalence of
(L^2) spaces when the measures bound each other by finite multiples. -/
def lpMeasureEquiv {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : Measure α}
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hμ : μ ≤ a • ν) (hν : ν ≤ b • μ) :
    Lp F 2 μ ≃L[ℝ] Lp F 2 ν := by
  let forward : Lp F 2 μ →L[ℝ] Lp F 2 ν := Lp.LpToLpOfMeasureLeSMul hb hν
  let back : Lp F 2 ν →L[ℝ] Lp F 2 μ := Lp.LpToLpOfMeasureLeSMul ha hμ
  refine
    { __ := forward.toLinearMap
      invFun := back
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := forward.continuous
      continuous_invFun := back.continuous }
  · intro u
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ha hμ (forward u)).trans
      ((Measure.absolutelyContinuous_of_le_smul hμ) (Lp.coeFn_LpToLpOfMeasureLeSMul hb hν u))
  · intro v
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul hb hν (back v)).trans
      ((Measure.absolutelyContinuous_of_le_smul hν) (Lp.coeFn_LpToLpOfMeasureLeSMul ha hμ v))

theorem lpMeasureEquiv_ae {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : Measure α}
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hμ : μ ≤ a • ν) (hν : ν ≤ b • μ)
    (u : Lp F 2 μ) : lpMeasureEquiv ha hb hμ hν u =ᵐ[ν] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hb hν u

variable {n : ℕ}

/-- Fixed-input bounds on a positive continuous density. Positivity and all
bounds refer to the physical sphere. -/
structure RoundDensityBounds (ρ : Amb n → ℝ) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le (x : Amb n) : ‖x‖ = Real.sqrt n → lower ≤ ρ x
  le_upper (x : Amb n) : ‖x‖ = Real.sqrt n → ρ x ≤ upper

theorem exists_roundDensityBounds {ρ : Amb n → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x) :
    Nonempty (RoundDensityBounds ρ) := by
  let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hS : (sphere (0 : Amb n) (Real.sqrt n)).Nonempty := by
    refine ⟨Real.sqrt n • e 0, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), e.orthonormal.norm_eq_one, mul_one]
  have hcompact := isCompact_sphere (0 : Amb n) (Real.sqrt n)
  obtain ⟨x₀, hx₀, hmin⟩ := hcompact.exists_isMinOn hS hρ.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hcompact.exists_isMaxOn hS hρ.continuousOn
  exact ⟨⟨ρ x₀, ρ x₁, hpos x₀ (by simpa using hx₀),
    fun x hx => hmin (by simpa using hx),
    fun x hx => hmax (by simpa using hx)⟩⟩

theorem RoundDensityBounds.weighted_le {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) :
    weighted ρ ≤ ENNReal.ofReal p.upper • round n := by
  rw [← withDensity_const, weighted]
  apply withDensity_mono
  exact (round_support n).mono fun x hx => ENNReal.ofReal_le_ofReal (p.le_upper x hx)

theorem RoundDensityBounds.le_weighted {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) :
    round n ≤ (ENNReal.ofReal p.lower)⁻¹ • weighted ρ := by
  have h : ENNReal.ofReal p.lower • round n ≤ weighted ρ := by
    rw [← withDensity_const, weighted]
    apply withDensity_mono
    exact (round_support n).mono fun x hx => ENNReal.ofReal_le_ofReal (p.lower_le x hx)
  have hm : (ENNReal.ofReal p.lower)⁻¹ • (ENNReal.ofReal p.lower • round n) ≤
      (ENNReal.ofReal p.lower)⁻¹ • weighted ρ := by
    refine Measure.le_iff.2 fun S hS => ?_
    simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (h S) (show 0 ≤ (ENNReal.ofReal p.lower)⁻¹ from bot_le)
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr p.lower_pos).ne'
    ENNReal.ofReal_ne_top, one_smul] at hm

/-- (L^2(omega)) and (L^2(hoomega)) use the same measurable classes. -/
def RoundDensityBounds.volumeToWeighted {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) :
    Lp ℝ 2 (round n) ≃L[ℝ] Lp ℝ 2 (weighted ρ) :=
  lpMeasureEquiv (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
    ENNReal.ofReal_ne_top p.le_weighted p.weighted_le

theorem RoundDensityBounds.volumeToWeighted_ae {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (f : Lp ℝ 2 (round n)) : p.volumeToWeighted f =ᵐ[weighted ρ] f :=
  lpMeasureEquiv_ae (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
    ENNReal.ofReal_ne_top p.le_weighted p.weighted_le f

def RoundDensityBounds.positiveExtension {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (x : Amb n) : ℝ := max (ρ x) p.lower

theorem RoundDensityBounds.positiveExtension_pos {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (x : Amb n) : 0 < p.positiveExtension x := p.lower_pos.trans_le (le_max_right _ _)

theorem RoundDensityBounds.positiveExtension_ae {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) :
    p.positiveExtension =ᵐ[round n] ρ :=
  (round_support n).mono fun x hx => max_eq_left (p.lower_le x hx)

theorem RoundDensityBounds.continuous_positiveExtension {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) : Continuous p.positiveExtension :=
  hρ.max continuous_const

end YauGap.Moving
