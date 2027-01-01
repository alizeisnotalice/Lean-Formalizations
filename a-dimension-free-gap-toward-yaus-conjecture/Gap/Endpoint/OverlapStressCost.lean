module

public import Gap.Endpoint.OverlapTimePairing
public import Gap.Endpoint.WeakExteriorTermwise

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection Mixed
open scoped ENNReal Topology InnerProductSpace

variable {T : Type*} [MeasurableSpace T] {n : ℕ}

/-- Pointwise Cauchy–Schwarz for the physical positive stress. -/
theorem stress_inner_abs_le_sqrt {A : End n}
    (hSym : ∀ u v, ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ) (hPos : ∀ u, 0 ≤ ⟪A u,u⟫_ℝ)
    (u v : Amb n) :
    |⟪A u,v⟫_ℝ| ≤ Real.sqrt ⟪A u,u⟫_ℝ * Real.sqrt ⟪A v,v⟫_ℝ := by
  have hCross : ⟪A v,u⟫_ℝ = ⟪A u,v⟫_ℝ := (hSym v u).trans (real_inner_comm _ _)
  have hQ (r : ℝ) :
      0 ≤ ⟪A u,u⟫_ℝ*(r*r)+(2*⟪A u,v⟫_ℝ)*r+⟪A v,v⟫_ℝ := by
    have hh := hPos (r • u + v)
    simp only [map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hCross] at hh
    linarith only [hh]
  have hDisc := discrim_le_zero hQ
  unfold discrim at hDisc
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (hPos u),Real.sq_sqrt (hPos v)]
  nlinarith only [hDisc]

/-- Time Cauchy–Schwarz in the actual positive stress seminorm on
one tangent plane. The measure is the unweighted log-time overlap. -/
theorem overlap_stress_point (ν : Measure T) (D : Set T) (hD : MeasurableSet D)
    {A : End n} (hSym : ∀ u v, ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ) (hPos : ∀ u, 0 ≤ ⟪A u,u⟫_ℝ)
    (hA : ∀ u, ⟪A u,u⟫_ℝ ≤ ‖u‖^2)
    {F : T → Amb n} (hF : MemLp F 2 ν) (hFi : Integrable F ν)
    {L : ℝ} (hL : 0 ≤ L) (hO : ν D ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ t ∂ν, t ∉ D → F t=0) :
    let W := ∫ t,F t ∂ν
    ⟪A W,W⟫_ℝ ≤ L*(∫ t,⟪A (F t),F t⟫_ℝ ∂ν) := by
  let W := ∫ t,F t ∂ν
  change ⟪A W,W⟫_ℝ ≤ _
  let g t := Real.sqrt ⟪A (F t),F t⟫_ℝ
  have hgM : AEStronglyMeasurable g ν := Real.continuous_sqrt.comp_aestronglyMeasurable
    ((A.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).inner hF.aestronglyMeasurable)
  have hgN (t : T) : ‖g t‖ ≤ ‖F t‖ := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_sq (norm_nonneg (F t))]
    exact Real.sqrt_le_sqrt (hA _)
  have hg : MemLp g 2 ν := hF.norm.mono' hgM (Eventually.of_forall hgN)
  have hGi : Integrable g ν := hFi.norm.mono' hgM (Eventually.of_forall hgN)
  have hGnonneg : 0 ≤ ∫ t,g t ∂ν := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hSq := overlap_integral_norm_sq ν D hD hg hL hO
    (hSupp.mono fun t ht htD => by simp [g,ht htD])
  simp only [Real.norm_of_nonneg hGnonneg] at hSq
  have hGsq (t : T) : ‖g t‖^2 = ⟪A (F t),F t⟫_ℝ := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hPos _)]
  simp_rw [hGsq] at hSq
  have hW : ⟪A W,W⟫_ℝ ≤ Real.sqrt ⟪A W,W⟫_ℝ*(∫ t,g t ∂ν) := by
    calc
      _ = ∫ t,⟪A W,F t⟫_ℝ ∂ν := (integral_inner hFi (A W)).symm
      _ ≤ _ := by
        rw [← integral_const_mul]
        apply integral_mono (hFi.const_inner _) (hGi.const_mul _)
        intro t
        exact (le_abs_self _).trans (stress_inner_abs_le_sqrt hSym hPos W (F t))
  by_cases hZero : ⟪A W,W⟫_ℝ = 0
  · rw [hZero]
    exact mul_nonneg hL (integral_nonneg fun _ => hPos _)
  · have hP := Real.sqrt_pos.2 (lt_of_le_of_ne (hPos W) (Ne.symm hZero))
    have hh : Real.sqrt ⟪A W,W⟫_ℝ ≤ ∫ t,g t ∂ν := by
      apply le_of_mul_le_mul_left _ hP
      rw [← pow_two,Real.sq_sqrt (hPos W)]
      exact hW
    exact (show ⟪A W,W⟫_ℝ ≤ (∫ t,g t ∂ν)^2 by
      simpa only [Real.sq_sqrt (hPos W)] using
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2)).trans hSq

/-- The intrinsic term of the full logarithmic mixed one-form is
bounded with the same dimension-free overlap and its true physical
stress density in the product integral. -/
theorem overlap_stress_integral (ν : Measure T) [SFinite ν]
    {ρ : Amb n → ℝ} {A : Amb n → End n} (pair : SmoothPair ρ A)
    {F : Amb n × T → Amb n} (hF : MemLp F 2 ((round n).prod ν))
    (S : Set (Amb n × T)) (hS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    (hO : ∀ᵐ x ∂round n, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂(round n).prod ν, z ∉ S → F z=0)
    (hW : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 (round n)) :
    intrinsic ρ A (hW.toLp _) ≤
      L*(∫ z,⟪A z.1 (F z),F z⟫_ℝ ∂(weighted ρ).prod ν) := by
  let ω := round n
  let τ := weighted ρ
  let W x := ∫ t,F (x,t) ∂ν
  let E (z : Amb n × T) := ⟪A z.1 (F z),F z⟫_ℝ
  obtain ⟨p⟩ := exists_roundDensityBounds pair.1.continuous (fun x hx => (pair.2.2.2 x hx).1)
  let _ := pair.2.2.1.1
  have hA : τ ≪ ω := withDensity_absolutelyContinuous _ _
  have hAprod : τ.prod ν ≪ ω.prod ν := hA.prod Measure.AbsolutelyContinuous.rfl
  have hFτ : MemLp F 2 (τ.prod ν) := by
    apply (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono p.weighted_le le_rfl
  have hWτ : MemLp W 2 τ := (hW.smul_measure ENNReal.ofReal_ne_top).mono_measure p.weighted_le
  have hE : Integrable E (τ.prod ν) := by
    have hAm : AEStronglyMeasurable (fun z : Amb n × T => A z.1) (τ.prod ν) :=
      (pair.2.1.continuous.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable
    have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    refine (hFτ.integrable_norm_pow (p := 2) (by norm_num)).mono'
      (hApply.comp_aestronglyMeasurable
          (hAm.prodMk hFτ.aestronglyMeasurable) |>.inner hFτ.aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1] with z hz
    change ‖E z‖ ≤ ‖F z‖^2
    rw [Real.norm_of_nonneg (hz.2.2.1 _)]
    exact hz.2.2.2.1 _
  have hId : intrinsic ρ A (hW.toLp _) = ∫ x,⟪A x (W x),W x⟫_ℝ ∂τ := by
    have hRep : hW.toLp _ =ᵐ[τ] W := hA.ae_le hW.coeFn_toLp
    exact integral_congr_ae (hRep.mono fun x hx => congrArg (fun v : Amb n => ⟪A x v,v⟫_ℝ) hx)
  rw [hId,integral_prod E hE,← integral_const_mul]
  refine integral_mono_ae (weak_stress_energy_integrable pair hWτ)
    (hE.integral_prod_left.const_mul L) ?_
  have hSF := (hFτ.integrable_norm_pow (p := 2) (by norm_num)).prod_right_ae
  have hMeasF := hFτ.aestronglyMeasurable.prodMk_left
  have hFi := overlap_integral_ae_integrable τ ν hFτ S hS (hA.ae_le hO) (hAprod.ae_le hSupp)
  filter_upwards [hA.ae_le hO,Measure.ae_ae_of_ae_prod (hAprod.ae_le hSupp),hSF,hMeasF,hFi,
    pair.2.2.1.2.2.2.1] with x hx hxs hsq hm hfi hAx
  let D := {t : T | (x,t) ∈ S}
  have hD : MeasurableSet D := hS.preimage (measurable_const.prodMk measurable_id)
  exact overlap_stress_point ν D hD hAx.2.1 hAx.2.2.1 hAx.2.2.2.1
    ((memLp_two_iff_integrable_sq_norm hm).mpr hsq) hfi hL hx hxs

end YauGap.Endpoint
