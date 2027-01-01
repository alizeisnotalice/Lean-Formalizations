module

public import Gap.Recovery.PotentialHeatBand
public import Gap.Recovery.FixedBivectorHeat
public import Gap.Selection.WeightedHeatSemigroup

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology ENNReal TensorProduct

variable {n : ℕ}

/-- Forward density at one further heat time, using the kernel semigroup
identity on the actual round sphere. -/
theorem heatObservationLaw_density (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, kernel n t y x ∂heatObservationLaw μ q) = ∫ y, kernel n (q+t) y x ∂μ := by
  have hc : Continuous (fun y => kernel n t y x) := by
    simpa only [fun y => kernel_symm t y x] using (kernel_slice hn ht x).continuous
  rw [heatObservationLaw_integral hn μ hμ hq hc]
  apply integral_congr_ae
  exact hμ.mono fun y hy => by
    simp only [heatApply,ite_eq_right hq.ne']
    exact kernel_semigroup_on_sphere hn ht hq hy hx

/-- Composition of the physical heated observation measures, with no
absolute continuity required of the starting measure. -/
theorem heatObservationLaw_comp (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    heatObservationLaw (heatObservationLaw μ q) t = heatObservationLaw μ (q+t) := by
  unfold heatObservationLaw
  apply withDensity_congr_ae
  exact (round_support n).mono fun x hx => congrArg ENNReal.ofReal
    (heatObservationLaw_density hn μ hμ hq ht hx)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- True scalar-kernel heat applied componentwise in a fixed Banach space. -/
def fixedSpaceHeat (n : ℕ) (t : ℝ) (F : Amb n → V) (x : Amb n) : V :=
  ∫ y, kernel n t x y • F y ∂round n

theorem fixedSpaceHeat_continuous (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : Continuous F) : Continuous (fixedSpaceHeat n t F) :=
  (Smoothing.round_param n).continuous_integral
    (((actual_heat_kernel hn).1 t ht).continuous.smul (hF.comp continuous_snd))

/-- Norm Jensen for the real scalar heat in a fixed vector space. -/
theorem fixedSpaceHeat_norm_le (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {F : Amb n → V} (hF : Continuous F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖fixedSpaceHeat n t F x‖ ≤ heatApply (kernel n) t (fun y => ‖F y‖) x := by
  unfold fixedSpaceHeat
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [heatApply,ite_eq_right ht.ne']
  apply integral_congr_ae
  exact (round_support n).mono fun y hy => by
    change ‖kernel n t x y • F y‖ = kernel n t x y * ‖F y‖
    rw [norm_smul,Real.norm_of_nonneg (kernel_positive hn ht hx hy).le]

/-- The L¹ Jensen step over two actual heat increments in (M:35). -/
theorem fixedSpaceHeat_observed_norm_le (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    {F : Amb n → V} (hF : Continuous F) :
    (∫ x, ‖fixedSpaceHeat n t F x‖ ∂heatObservationLaw μ q) ≤
      ∫ x, ‖F x‖ ∂heatObservationLaw μ (q+t) := by
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have hν := heatObservationLaw_support μ q
  have hL : (∫ x, ‖fixedSpaceHeat n t F x‖ ∂ν) ≤
      ∫ x, heatApply (kernel n) t (fun y => ‖F y‖) x ∂ν := by
    refine integral_mono_ae
      ((memLp_roundSupport hν (fixedSpaceHeat_continuous hn ht hF).norm).integrable (by norm_num))
      ((memLp_roundSupport hν (round_heat_contDiff_of_continuous hn ht hF.norm).continuous).integrable (by norm_num)) ?_
    exact hν.mono fun x hx => fixedSpaceHeat_norm_le hn ht hF hx
  exact hL.trans_eq ((heatObservationLaw_integral hn ν hν ht hF.norm).symm.trans
    (congrArg (fun m : Measure (Amb n) => ∫ x, ‖F x‖ ∂m) (heatObservationLaw_comp hn μ hμ hq ht)))

end YauGap.Recovery
