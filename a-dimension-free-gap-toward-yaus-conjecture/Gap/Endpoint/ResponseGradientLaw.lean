module

public import Gap.Angular.SelectedClipping

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}

/-- The sum of the stress gradient law and the scaled round gradient law
of the very same response, with no renormalization by components. -/
def responseGradientLaw (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (a : Amb n → ℝ) : Measure (Amb n) :=
  (weighted ρ).withDensity (fun x => ENNReal.ofReal ⟪A x (gradient a x),gradient a x⟫_ℝ) +
  ENNReal.ofReal s • (round n).withDensity (fun x => ENNReal.ofReal (‖gradS a x‖^2))

theorem responseGradientLaw_apply (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (ha : ContDiff ℝ ∞ a) {S : Set (Amb n)} (hS : MeasurableSet S) :
    responseGradientLaw ρ A s a S = ENNReal.ofReal
      ((∫ x in S, ⟪A x (gradient a x),gradient a x⟫_ℝ ∂weighted ρ)+
        s*(∫ x in S, ‖gradS a x‖^2 ∂round n)) := by
  let τ := weighted ρ
  let q x := ⟪A x (gradient a x),gradient a x⟫_ℝ
  let v x := ‖gradS a x‖^2
  have hq : Integrable q τ :=
    h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient ha).continuous).inner
      (contDiff_gradient ha).continuous)
  have hq₀ : ∀ᵐ x ∂τ, 0 ≤ q x := h.2.2.1.2.2.2.1.mono (fun _ hx => hx.2.2.1 _)
  have hv : Integrable v (round n) :=
    (isotropic_round_stress hn).integrable ((contDiff_gradS ha).continuous.norm.pow 2)
  have hv₀ : ∀ᵐ x ∂round n, 0 ≤ v x := Eventually.of_forall (fun _ => sq_nonneg _)
  have hQ := ofReal_integral_eq_lintegral_ofReal (hq.integrableOn (s := S))
    (ae_restrict_of_ae (s := S) hq₀)
  have hV := ofReal_integral_eq_lintegral_ofReal (hv.integrableOn (s := S))
    (ae_restrict_of_ae (s := S) hv₀)
  unfold responseGradientLaw
  rw [add_apply,smul_apply,smul_eq_mul,withDensity_apply _ hS,withDensity_apply _ hS]
  change (∫⁻ x in S, ENNReal.ofReal (q x) ∂τ) +
      ENNReal.ofReal s*(∫⁻ x in S, ENNReal.ofReal (v x) ∂round n) = _
  rw [← hQ,← hV,← ENNReal.ofReal_mul hs,← ENNReal.ofReal_add
    (integral_nonneg_of_ae (ae_restrict_of_ae hq₀))
    (mul_nonneg hs (integral_nonneg_of_ae (ae_restrict_of_ae hv₀)))]

theorem responseGradientLaw_isFinite (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (ha : ContDiff ℝ ∞ a) :
    IsFiniteMeasure (responseGradientLaw ρ A s a) :=
  ⟨(responseGradientLaw_apply hn h hs ha MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top⟩

theorem responseGradientLaw_clipRegion (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) (ha : ContDiff ℝ ∞ a) {H : Amb n → ℝ} (hH : Measurable H) :
    responseGradientLaw ρ A s a {x | |a x| ≤ H x} =
      ENNReal.ofReal (clipRegionBudget n ρ A s a H) :=
  responseGradientLaw_apply hn h hs ha (measurableSet_le ha.continuous.abs.measurable hH)

end YauGap.Endpoint
