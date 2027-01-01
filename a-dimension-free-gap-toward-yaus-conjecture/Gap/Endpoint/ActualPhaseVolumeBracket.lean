module

public import Gap.Endpoint.ActualPhaseVolumeBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Components
open scoped ENNReal

/-- Integrate the actual local primitive estimates over untruncated
logarithmic time. This includes arbitrary measurable phase components
whose source mass is bounded independently of the frequency. -/
theorem actual_phase_volume_bracket {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (S : CommonPhysicalSources hn p h s ι) {c C T r : ℝ}
    (B : Transport.Range S c C T) (hr : r ∈ Ioc 0 1)
    (g : ℝ → Amb n → ℝ) (h₂ : ∀ t, MemLp (ρ*g t) 2 (round n))
    (hg : ∀ t ∈ Ioc 0 T, Source S c C t (g t)) :
    let L t := (h₂ t).toLp (ρ*g t)
    ∃ u : ℝ → RoundDomain n,
      (∀ t, ∀ ht : t ∈ Ioc 0 T,
        roundH2Value (u t) = s⁻¹ • roundHeatL2Primitive hn (mul_pos hr.1 ht.1).le (L t) ∧
        roundH2D n (u t) = s⁻¹ • (L t-roundHeatL2At hn (r*t) (L t))) ∧
      (∫⁻ t, ENNReal.ofReal (s*‖roundH2Gradient (u t)‖^2) ∂logTime T) ≤
        ENNReal.ofReal (4*traceConstant C*r^(49/100 : ℝ))*
          ∫⁻ t, ENNReal.ofReal (cost S (g t)) ∂logTime T := by
  classical
  let L t := (h₂ t).toLp (ρ*g t)
  let K := 4*traceConstant C*r^(49/100 : ℝ)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num)
    (traceConstant_nonneg (B.hc.le.trans B.hcc))) (Real.rpow_nonneg hr.1.le _)
  have hStage (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ∃ u : RoundDomain n,
      roundH2Value u = s⁻¹ • roundHeatL2Primitive hn (mul_pos hr.1 ht.1).le (L t) ∧
      roundH2D n u = s⁻¹ • (L t-roundHeatL2At hn (r*t) (L t)) ∧
      s*‖roundH2Gradient u‖^2 ≤ K*cost S (g t) :=
    actual_phase_volume_bound S B ht hr (hg t ht) (h₂ t)
  let u (t : ℝ) := if ht : t ∈ Ioc 0 T then (hStage t ht).choose else 0
  have hu (t : ℝ) (ht : t ∈ Ioc 0 T) : u t=(hStage t ht).choose := dif_pos ht
  refine ⟨u,fun t ht => ?_,?_⟩
  · rw [hu t ht]
    exact ⟨(hStage t ht).choose_spec.1,(hStage t ht).choose_spec.2.1⟩
  have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hPt : ∀ᵐ t ∂logTime T, ENNReal.ofReal (s*‖roundH2Gradient (u t)‖^2) ≤
      ENNReal.ofReal K*ENNReal.ofReal (cost S (g t)) := by
    filter_upwards [hTime] with t ht
    rw [← ENNReal.ofReal_mul hK,hu t ht]
    exact ENNReal.ofReal_le_ofReal (hStage t ht).choose_spec.2.2
  exact (lintegral_mono_ae hPt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- Every real component dominated by the actual activation amplitude
has a frequency-independent (M:16) source cost on its positive
common weight levels. -/
theorem actual_phase_cost_le_activation_mass {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) {c C t a : ℝ} (ha : 0 < a)
    {g u : Amb n → ℝ} (hg : Source S c C t g)
    (hu : MemLp u 2 (weighted ρ))
    (hDom : ∀ᵐ x ∂weighted ρ, |g x| ≤ |u x|)
    (hLevel : ∀ᵐ x ∂weighted ρ, g x ≠ 0 → a ≤ S.weight x) :
    cost S g ≤ a⁻¹*massSq (weighted ρ) u := by
  unfold cost massSq
  rw [← integral_const_mul]
  apply integral_mono_ae hg.budget (hu.integrable_sq.const_mul _)
  filter_upwards [hDom,hLevel] with x hx hy
  by_cases he : g x = 0
  · rw [he,zero_pow (by norm_num : 2 ≠ 0),zero_div]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)
  have hW : 0 < S.weight x := ha.trans_le (hy he)
  have hG := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sq_abs] at hG
  exact (div_le_div_of_nonneg_right hG hW.le).trans
    (by rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_left (sq_nonneg _) ha (hy he))

end YauGap.Endpoint
