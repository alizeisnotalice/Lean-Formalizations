module

public import Gap.Endpoint.ActualPhaseSource

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Components
open scoped ENNReal

/-- The source budget for the actual activated phase in (P:29), summed
with the original dyadic weights. Each amplitude may use its own
common moving scale. The uniform level lower bound and activated
mass budget are the ones needed from the preceding selection. -/
theorem actual_phase_family_volume {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ}
    {I J : Type*} (I₀ : Finset I) (S : I → CommonPhysicalSources hn p h s J)
    {T r K a : ℝ} (hr : r ∈ Ioc 0 1) (hK : 0 < K) (ha : 0 < a)
    (H : ∀ i ∈ I₀, Transport.Range (S i) (1/8) 16 T)
    (idx : I → J) (hIdx : ∀ i ∈ I₀, idx i ∈ (S i).indices)
    (hB : ∀ i ∈ I₀, ((S i).component (idx i)).b < 1/16)
    (hLevel : ∀ i ∈ I₀, a ≤ (S i).c (idx i)*(5/16-((S i).component (idx i)).b)^4)
    (z : I → ℝ → Amb n → Fin 5 → ℝ)
    (hz : ∀ i ∈ I₀, ∀ t, Measurable (z i t))
    (hz₂ : ∀ i ∈ I₀, ∀ t x, z i t x 2 = weightedH2Value p ((S i).component (idx i)).u x)
    (hz₄ : ∀ i ∈ I₀, ∀ t x, z i t x 4 = (S i).scale t x/s)
    (P : I → Amb n → ℝ) (hP : ∀ i ∈ I₀, Measurable (P i)) (hPB : ∀ i x, |P i x| ≤ 1)
    (weight : I → ℝ≥0∞) :
    let w i t x := activatedFactor K (z i t x)
    let g i t x := w i t x*P i x
    ∃ U : I → ℝ → RoundDomain n,
      (∀ i ∈ I₀, ∀ t, ∀ ht : t ∈ Ioc 0 T,
        ∃ h₂ : MemLp (ρ*g i t) 2 (round n),
          let L := h₂.toLp (ρ*g i t)
          roundH2Value (U i t) = s⁻¹ • roundHeatL2Primitive hn (mul_pos hr.1 ht.1).le L ∧
          roundH2D n (U i t) = s⁻¹ • (L-roundHeatL2At hn (r*t) L)) ∧
      (∑ i ∈ I₀, weight i*(∫⁻ t, ENNReal.ofReal (s*‖roundH2Gradient (U i t)‖^2) ∂logTime T)) ≤
        ENNReal.ofReal (4*traceConstant 16*r^(49/100 : ℝ)*a⁻¹)*
          ∑ i ∈ I₀, weight i*(∫⁻ t, ENNReal.ofReal (massSq (weighted ρ) (w i t)) ∂logTime T) := by
  classical
  let w i t x := activatedFactor K (z i t x)
  let g i t x := w i t x*P i x
  let K₀ := 4*traceConstant 16*r^(49/100:ℝ)
  let L i := (S i).c (idx i)*(5/16-((S i).component (idx i)).b)^4
  have hK₀ : 0 ≤ K₀ := mul_nonneg (mul_nonneg (by norm_num)
    (traceConstant_nonneg (by norm_num))) (Real.rpow_nonneg hr.1.le _)
  have hS (i : I) (hi : i ∈ I₀) (t : ℝ) :=
    actual_activation_phase_source (S i) (H i hi).hs (hIdx i hi) (hB i hi) hK
      (hz i hi t) (hz₂ i hi t) (hz₄ i hi t) (hP i hi) (hPB i)
  have hLocal (i : I) (hi : i ∈ I₀) :
    ∃ U : ℝ → RoundDomain n,
      (∀ t, ∀ ht : t ∈ Ioc 0 T,
        ∃ h₂ : MemLp (ρ*g i t) 2 (round n),
          let L := h₂.toLp (ρ*g i t)
          roundH2Value (U t) = s⁻¹ • roundHeatL2Primitive hn (mul_pos hr.1 ht.1).le L ∧
          roundH2D n (U t) = s⁻¹ • (L-roundHeatL2At hn (r*t) L)) ∧
      (∫⁻ t, ENNReal.ofReal (s*‖roundH2Gradient (U t)‖^2) ∂logTime T) ≤
        ENNReal.ofReal (K₀*a⁻¹)*(∫⁻ t, ENNReal.ofReal (massSq (weighted ρ) (w i t)) ∂logTime T) := by
    let B := H i hi
    have h₂ (t : ℝ) : MemLp (ρ*g i t) 2 (round n) := (hS i hi t).2.1
    obtain ⟨V,hV,hI⟩ := actual_phase_volume_bracket (S i) B hr (g i) h₂
      (fun t _ => (hS i hi t).1)
    refine ⟨V,fun t ht => ⟨h₂ t,hV t ht⟩,hI.trans ?_⟩
    have hPt (t : ℝ) : ENNReal.ofReal (cost (S i) (g i t)) ≤
        ENNReal.ofReal (a⁻¹)*ENNReal.ofReal (massSq (weighted ρ) (w i t)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      apply ENNReal.ofReal_le_ofReal
      have h := (hS i hi t).2.2
      exact h.trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ ha (hLevel i hi)) (integral_nonneg fun _ => sq_nonneg _))
    change ENNReal.ofReal K₀*(∫⁻ t, ENNReal.ofReal (cost (S i) (g i t)) ∂logTime T) ≤ _
    apply (mul_le_mul' le_rfl (lintegral_mono hPt)).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul hK₀]
  let U (i : I) := if hi : i ∈ I₀ then (hLocal i hi).choose else 0
  have hU (i : I) (hi : i ∈ I₀) : U i = (hLocal i hi).choose := dite_eq_left hi
  refine ⟨U,fun i hi t ht => ?_,?_⟩
  · rw [hU i hi]
    exact (hLocal i hi).choose_spec.1 t ht
  · change (∑ i ∈ I₀, weight i*(∫⁻ t, ENNReal.ofReal (s*‖roundH2Gradient (U i t)‖^2) ∂logTime T)) ≤
      ENNReal.ofReal (K₀*a⁻¹)*_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [hU i hi,mul_left_comm]
    exact mul_le_mul' le_rfl (hLocal i hi).choose_spec.2

end YauGap.Endpoint
