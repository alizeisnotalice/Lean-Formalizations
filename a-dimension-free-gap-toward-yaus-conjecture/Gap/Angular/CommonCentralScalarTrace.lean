module

public import Gap.Angular.CommonRatioTrace
public import Gap.Endpoint.CommonRestrictedBandHeat

open MeasureTheory Filter Set InnerProductSpace YauGap.Heat YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The common trace on an actual fixed central band, in the form needed
by the normalized positive potential multiplier. -/
theorem actual_common_central_scalar_trace (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c C t : ℝ} (hc : 0 < c) (hcC : c ≤ C) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηS : ∀ x ∉ centralBand c C s Q.scale t, η x = 0) :
    let K := (2+4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2)*(24*C*Real.exp 1935000)
    (∫ x,Q.weight x*η x^2 ∂weighted ρ) ≤ K*s*scalarFirstEnergy t η := by
  let τ := weighted ρ
  let S := centralBand c C s Q.scale t
  let σ := Q.law.restrict S
  let D := 24*C*Real.exp 1935000
  have hC : 0 ≤ C := hc.le.trans hcC
  have hD : 0 ≤ D := by unfold D; positivity
  have hv : Continuous (Q.scale t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (Q.spatial hs ht (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv.measurable).inter
    (measurableSet_le hv.measurable measurable_const)
  obtain ⟨hW₀,hWm,hWB⟩ := Q.weight_bounded hs.le
  let Vmax := ∑ j ∈ Q.indices,Q.c j*(Q.component j).M^4
  let : IsProbabilityMeasure τ := h.2.2.1.1
  have hWi : Integrable Q.weight τ := Integrable.of_bound hWm Vmax (hWB.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
  let : IsFiniteMeasure Q.law := isFiniteMeasure_withDensity_ofReal hWi.2
  have hσR : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1)
  have hDensity (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y,kernel n r y x ∂σ) ≤ D*(2:ℝ)^(0:ℤ)*(s/t)*(t/r)^(51/100:ℝ) := by
    have hBound := Q.restricted_band_heat hs hc hcC ht htU hsmall ⟨hr,hrt⟩ hx
    let J := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (Q.scale t x))
    change measureHeat σ r x ≤ D*(s/t)*(t/r)^(51/100:ℝ)*Real.exp (-(J^2/245760000)) at hBound
    have he : (∫ y,kernel n r y x ∂σ) = measureHeat σ r x := by
      unfold measureHeat
      exact integral_congr_ae (ae_of_all _ fun y ↦ kernel_symm _ _ _)
    rw [he,zpow_zero,mul_one]
    exact hBound.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hTrace := common_ratio_scalar_trace hn hσR hs ht hD 0 hDensity hη
  change (∫ x,η x^2 ∂σ) ≤ ((2+4/(1-(2:ℝ)^(-(49/200:ℝ)))^2)*D)*(2:ℝ)^(0:ℤ)*s*scalarFirstEnergy t η at hTrace
  have hEq : (∫ x,η x^2 ∂σ) = ∫ x,Q.weight x*η x^2 ∂τ := by
    change (∫ x,η x^2 ∂(τ.withDensity (fun x ↦ ENNReal.ofReal (Q.weight x))).restrict S) = _
    rw [restrict_withDensity hS,integral_withDensity_eq_integral_toReal_smul₀
      (hWm.mono_measure Measure.restrict_le_self).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ x in S,Q.weight x*η x^2 ∂τ := integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [ENNReal.toReal_ofReal (hW₀ x),smul_eq_mul])
      _ = ∫ x,Q.weight x*η x^2 ∂τ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hηS x hx]; simp)
  rw [hEq,zpow_zero,mul_one] at hTrace
  exact hTrace

end YauGap.Geometry
