module

public import Gap.Endpoint.Activation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set
open scoped ContDiff ENNReal

/-- A monotone smooth cutoff, zero through the first endpoint and one from
the second endpoint. -/
def risingCutoff (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

theorem risingCutoff_nonneg (a b x : ℝ) : 0 ≤ risingCutoff a b x :=
  Real.smoothTransition.nonneg _

theorem risingCutoff_le_one (a b x : ℝ) : risingCutoff a b x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem risingCutoff_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    risingCutoff a b x = 0 := by
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le)

theorem risingCutoff_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    risingCutoff a b x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  simpa only [one_mul] using sub_le_sub_right hx a

theorem risingCutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (risingCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The five-variable activation in (P:13), realized by seven smooth ramps.
Its square form can be used whenever derivative estimates require a square
cutoff. Coordinates are the amplitude, the two base markers, the majorant,
and the moving heat scale divided by the selected scale. -/
def activationWeight (K : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  (risingCutoff (3 / 4) 1 (x 0) * (1 - risingCutoff 2 (9 / 4) (x 0)) *
    risingCutoff (7 / 16) (1 / 2) (x 1) *
    risingCutoff (7 / 16) (1 / 2) (x 2) *
    (1 - risingCutoff K (2 * K) (x 3)) *
    risingCutoff (1 / 2) 1 (x 4) * (1 - risingCutoff 2 4 (x 4))) ^ 2

theorem activationWeight_smooth (K : ℝ) : ContDiff ℝ ∞ (activationWeight K) := by
  have hEval (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => x i) :=
    contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i
  have hRamp (a b : ℝ) (i : Fin 5) :
      ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => risingCutoff a b (x i)) :=
    (risingCutoff_smooth a b).comp (hEval i)
  unfold activationWeight
  fun_prop (disch := exact hRamp _ _ _)

theorem activationWeight_le_one (K : ℝ) (x : Fin 5 → ℝ) :
    0 ≤ activationWeight K x ∧ activationWeight K x ≤ 1 := by
  have hup (a b t : ℝ) : risingCutoff a b t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨risingCutoff_nonneg _ _ _, risingCutoff_le_one _ _ _⟩
  have hdown (a b t : ℝ) : 1 - risingCutoff a b t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hup a b t).2, sub_le_self _ (hup a b t).1⟩
  have product {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      a * b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have h := product (product (product (product (product (product
    (hup (3 / 4) 1 (x 0)) (hdown 2 (9 / 4) (x 0))) (hup (7 / 16) (1 / 2) (x 1)))
    (hup (7 / 16) (1 / 2) (x 2))) (hdown K (2 * K) (x 3)))
    (hup (1 / 2) 1 (x 4))) (hdown 2 4 (x 4))
  constructor
  · unfold activationWeight
    positivity
  · exact pow_le_one₀ h.1 h.2

theorem activationWeight_eq_one {K : ℝ} (hK : 0 < K) {x : Fin 5 → ℝ}
    (hAmplitude : 1 ≤ x 0 ∧ x 0 ≤ 2)
    (hMarker₁ : 1 / 2 ≤ x 1) (hMarker₂ : 1 / 2 ≤ x 2)
    (hMajorant : x 3 ≤ K) (hScale : 1 ≤ x 4 ∧ x 4 ≤ 2) :
    activationWeight K x = 1 := by
  unfold activationWeight
  rw [risingCutoff_one (by norm_num) hAmplitude.1,
    risingCutoff_zero (by norm_num) hAmplitude.2,
    risingCutoff_one (by norm_num) hMarker₁, risingCutoff_one (by norm_num) hMarker₂,
    risingCutoff_zero (by linarith) hMajorant,
    risingCutoff_one (by norm_num) hScale.1, risingCutoff_zero (by norm_num) hScale.2]
  norm_num

theorem activationWeight_support {K : ℝ} (hK : 0 < K) {x : Fin 5 → ℝ}
    (hx : activationWeight K x ≠ 0) :
    (3 / 4 < x 0 ∧ x 0 < 9 / 4) ∧ 7 / 16 < x 1 ∧ 7 / 16 < x 2 ∧
      x 3 < 2 * K ∧ (1 / 2 < x 4 ∧ x 4 < 4) := by
  unfold activationWeight at hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩⟩ <;> by_contra! h
  · exact hx (by rw [risingCutoff_zero (by norm_num) h]; simp)
  · exact hx (by rw [risingCutoff_one (by norm_num) h]; simp)
  · exact hx (by rw [risingCutoff_zero (by norm_num) h]; simp)
  · exact hx (by rw [risingCutoff_zero (by norm_num) h]; simp)
  · exact hx (by rw [risingCutoff_one (by linarith) h]; simp)
  · exact hx (by rw [risingCutoff_zero (by norm_num) h]; simp)
  · exact hx (by rw [risingCutoff_one (by norm_num) h]; simp)

/-- The actual last cutoff of the activated initial law, equal to one on the
central activation described by (P:13). -/
def activatedFactor (K : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  risingCutoff (1 / 3) (2 / 3) (activationWeight K x)

theorem activatedFactor_eq_one {K : ℝ} (hK : 0 < K) {x : Fin 5 → ℝ}
    (hAmplitude : 1 ≤ x 0 ∧ x 0 ≤ 2)
    (hMarker₁ : 1 / 2 ≤ x 1) (hMarker₂ : 1 / 2 ≤ x 2)
    (hMajorant : x 3 ≤ K) (hScale : 1 ≤ x 4 ∧ x 4 ≤ 2) :
    activatedFactor K x = 1 := by
  rw [activatedFactor, activationWeight_eq_one hK hAmplitude hMarker₁ hMarker₂ hMajorant hScale]
  exact risingCutoff_one (by norm_num) (by norm_num)

/-- The positive mass on the retained crossing sets activates the actual
five-variable cutoff of Section 10.3 over a log-time interval. -/
theorem central_activation_lower_from_crossing
    {Ω ι : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) [SFinite τ] (indices : Finset ι) (weight : ι → ℝ≥0∞)
    (retained : ι → Set Ω) (ctx : ι → ℝ → Ω → Fin 5 → ℝ)
    (v : ι → Ω → ℝ → ℝ) {K T s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (hRetained : ∀ i ∈ indices, MeasurableSet (retained i))
    (hCtx : ∀ i, Measurable (Function.uncurry (ctx i)))
    (hScale : ∀ i t y, ctx i t y 4 = v i y t / s)
    (hCentral : ∀ i ∈ indices, ∀ y ∈ retained i, ∀ t,
      (1 ≤ ctx i t y 0 ∧ ctx i t y 0 ≤ 2) ∧ 1 / 2 ≤ ctx i t y 1 ∧
        1 / 2 ≤ ctx i t y 2 ∧ ctx i t y 3 ≤ K)
    (hContinuous : ∀ i ∈ indices, ∀ y ∈ retained i,
      Continuous (fun ℓ => Real.log (v i y (Real.exp ℓ) / s)))
    (hPositive : ∀ i ∈ indices, ∀ y ∈ retained i, ∀ t, 0 < t → 0 < v i y t)
    (hCrosses : ∀ i ∈ indices, ∀ y ∈ retained i, ∃ a b,
      a ≤ b ∧ Real.exp b ≤ T ∧ v i y (Real.exp a) ≤ s ∧ 2 * s ≤ v i y (Real.exp b) ∧
        ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
          Real.log (v i y (Real.exp t) / s) - Real.log (v i y (Real.exp r) / s) ≤ 96 * (t - r)) :
    ENNReal.ofReal (Real.log 2 / 96) * (∑ i ∈ indices, weight i * τ (retained i)) ≤
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y,
        (ENNReal.ofReal (activatedFactor K (ctx i t y))) ^ 2 ∂τ ∂logTime T := by
  let u := fun i t y => ENNReal.ofReal (activatedFactor K (ctx i t y))
  have hu : ∀ i, Measurable (Function.uncurry (u i)) := by
    intro i
    have hActivated : Continuous (activatedFactor K) :=
      ((risingCutoff_smooth (1 / 3) (2 / 3)).comp (activationWeight_smooth K)).continuous
    exact (hActivated.measurable.comp (hCtx i)).ennreal_ofReal
  apply activation_mass_lower τ indices weight T u retained _ hu hRetained
  intro i hi y hy
  obtain ⟨a, b, hab, hbT, ha, hb, hspeed⟩ := hCrosses i hi y hy
  refine (logTime_crossing_lower (v i y) (hContinuous i hi y hy)
    (hPositive i hi y hy) hs hab hbT (by norm_num : (0 : ℝ) < 96) ha hb hspeed).trans
    (measure_mono ?_)
  intro t ht
  have hvt : s ≤ v i y t ∧ v i y t ≤ 2 * s := ht
  have hBand : 1 ≤ ctx i t y 4 ∧ ctx i t y 4 ≤ 2 := by
    rw [hScale]
    exact ⟨(le_div_iff₀ hs).2 (by simpa only [one_mul] using hvt.1),
      (div_le_iff₀ hs).2 hvt.2⟩
  obtain ⟨hf, hF, hU, hM⟩ := hCentral i hi y hy t
  change ENNReal.ofReal (activatedFactor K (ctx i t y)) = 1
  rw [activatedFactor_eq_one hK hf hF hU hM hBand, ENNReal.ofReal_one]

end YauGap.Endpoint
