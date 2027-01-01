module

public import Gap.Endpoint.CommonRetainedActivationContext

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

def commonActivatedMass {n : ℕ} (ρ : Amb n → ℝ) (I : Finset ℕ) (T K : ℝ)
    (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 * ∫⁻ t, ∫⁻ x,
      (ENNReal.ofReal (activatedFactor K (ctx i t x)))^2 ∂weighted ρ ∂logTime T

/-- The common activation mass of (P:15) for the identical selected base
marker and identical pruned physical sources. The terminal error is explicit
and is proportional to the retained scale parameter, not the number of rows. -/
theorem CommonOrderObstacleFamily.retained_activation_mass
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J : ℕ} (hj : j ∈ Finset.Icc 2 J)
    (R : Finset ℕ) (hN : ∀ i ∈ R, i < O.N j) (M : Lp ℝ 2 (weighted ρ))
    {K T α : ℝ} (hK : 0 < K) (hT : 0 < T) (hTsmall : T ≤ 1/4) (hα : 0 ≤ α)
    (hR : ∀ i ∈ R, s*(amplitudeLevel i)^2 ≤ α)
    (hNorm : ∫⁻ x, ENNReal.ofReal ((a x)^2) ∂weighted ρ = 1)
    (hBase : HasBaseMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
      (coefficientOrderParameters L j).θ K R ha M (j := j)
      (by have := (Finset.mem_Icc.mp hj).1; omega))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hTU : 2*T ≤ commonOrderUpperTime (fun j => (coefficientOrderParameters L j).ε) J) :
    ∃ I : Finset ℕ, I ⊆ R ∧ ∃ hq : ∀ i ∈ I,
      ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0,
      ∃ S : ℕ → CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool)),
        (∀ i, ∀ hi : i ∈ I, S i = (O.physicalSources J i c hc (hq i hi)).pruneZero) ∧
        (∀ i ∈ I, 0 < weighted ρ (O.retainedMarker j i M K)) ∧
        (1/32 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 *
            weighted ρ (O.retainedMarker j i M K) ∧
        let ctx i := O.retainedContext j i M (S i)
        let m := commonActivatedMass ρ I T K ctx
        let w₀ := c j*(1/4:ℝ)^4
        let B := (3 : ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52 : ℝ)*8)/48)
        ENNReal.ofReal (Real.log 2/96)*(1/32 : ℝ≥0∞) ≤
            m + ENNReal.ofReal (Real.log 2/96)*ENNReal.ofReal (6*α/(T*w₀)) ∧
        m ≤ 12*B := by
  classical
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  obtain ⟨I,hIR,hSet,hMass,hq⟩ := O.retained_base_sets hj R hN M hBase
  let Y i := O.retainedMarker j i M K
  have hSet' : ∀ i ∈ I, MeasurableSet (Y i) ∧ 0 < weighted ρ (Y i) := hSet
  have hMass' : (1/32 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 * weighted ρ (Y i) := hMass
  have hIE : I.Nonempty := by
    by_contra! hz
    have he := hz
    rw [he, Finset.sum_empty] at hMass'
    norm_num at hMass'
  obtain ⟨i₀,hi₀⟩ := hIE
  let S (i : ℕ) := if hi : i ∈ I then (O.physicalSources J i c hc (hq i hi)).pruneZero
    else (O.physicalSources J i₀ c hc (hq i₀ hi₀)).pruneZero
  have hS (i : ℕ) (hi : i ∈ I) : S i = (O.physicalSources J i c hc (hq i hi)).pruneZero := dite_eq_left hi
  refine ⟨I,hIR,hq,S,hS,(fun i hi => (hSet' i hi).2),hMass',?_⟩
  let Y' i := Y i ∩ {x | ‖x‖ = Real.sqrt n}
  have hYeq (i : ℕ) : weighted ρ (Y' i) = weighted ρ (Y i) := O.retainedMarker_sphere_mass j i M K
  have hY'm (i : ℕ) (hi : i ∈ I) : MeasurableSet (Y' i) :=
    (hSet' i hi).1.inter (measurableSet_eq_fun continuous_norm.measurable measurable_const)
  let ctx i := O.retainedContext j i M (S i)
  have hCtx (i : ℕ) : Measurable (Function.uncurry (ctx i)) := O.retainedContext_measurable j i M (S i)
  have hTime (i : ℕ) (hi : i ∈ I) : 2*T ≤ (S i).U := by
    rw [hS i hi]
    exact hTU
  let w₀ := c j*(1/4:ℝ)^4
  have hw₀ : 0 < w₀ := mul_pos (hc j) (by norm_num)
  have hW (i : ℕ) (hi : i ∈ I) : ∀ᵐ x ∂(weighted ρ).restrict (Y' i), w₀ ≤ (S i).weight x := by
    have h := O.retained_weight_lower hj (hN i (hIR hi)) c hc (hq i hi)
    have hh := (Measure.restrict_le_self : (weighted ρ).restrict (Y' i) ≤ weighted ρ).absolutelyContinuous.ae_le h
    filter_upwards [hh, ae_restrict_mem (hY'm i hi)] with x hx hy
    rw [hS i hi]
    exact hx hy.1.2.2.1
  have hCentral (i : ℕ) (hi : i ∈ I) (x : Amb n) (hx : x ∈ Y' i) (t : ℝ) :
      (1 ≤ ctx i t x 0 ∧ ctx i t x 0 ≤ 2) ∧ 1/2 ≤ ctx i t x 1 ∧
        1/2 ≤ ctx i t x 2 ∧ ctx i t x 3 ≤ K := by
    have h := hx.1
    change (1 ≤ a x/amplitudeLevel i ∧ a x/amplitudeLevel i ≤ 2) ∧
      1/2 ≤ positiveObstacleMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
        (coefficientOrderParameters L j).θ (O.up j i) x ∧
      1/2 ≤ weightedH2Value p (O.up j i) x ∧ M x/amplitudeLevel i ≤ K
    exact ⟨⟨(one_le_div (amplitudeLevel_pos i)).mpr h.1.1,
      (div_le_iff₀ (amplitudeLevel_pos i)).mpr h.1.2.le⟩,
      h.2.1,h.2.2.1,(div_le_iff₀ (amplitudeLevel_pos i)).mpr h.2.2.2⟩
  let m i := ENNReal.ofReal (amplitudeLevel i)^2
  have hLower := common_physical_activation_mass S I m Y' hY'm
    (fun _ _ _ hx => hx.2) ctx hCtx hs hK hT hTsmall hw₀ hTime hW (fun _ _ _ => rfl) hCentral
  have hUpper := common_physical_activation_mass_upper S I a ha.continuous.measurable ctx
    (fun i _ => hCtx i) hK hs hTime (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  dsimp only at hLower hUpper
  simp_rw [hYeq] at hLower
  rw [hNorm,mul_one] at hUpper
  refine ⟨(mul_le_mul' le_rfl hMass').trans (hLower.trans ?_),hUpper⟩
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  have hAmp := retained_amplitude_weight_sum I hs hα (fun i hi => hR i (hIR hi))
  have hm : (∑ i ∈ I, m i) = ENNReal.ofReal (∑ i ∈ I,(amplitudeLevel i)^2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (amplitudeLevel i))]
    apply Finset.sum_congr rfl
    intro i hi
    exact (ENNReal.ofReal_pow (amplitudeLevel_pos i).le 2).symm
  rw [hm,← ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (amplitudeLevel i)))]
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 < T*w₀ := mul_pos hT hw₀
  apply (le_div_iff₀ hD).mpr
  calc
    _ = 3*(s*(∑ i ∈ I,(amplitudeLevel i)^2)) := by field_simp [hT.ne',hw₀.ne']
    _ ≤ 6*α := by linarith only [hAmp]

end YauGap.Endpoint
