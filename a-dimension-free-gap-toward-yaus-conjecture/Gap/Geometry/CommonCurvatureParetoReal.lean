module

public import Gap.Geometry.CommonInitialRealW20
public import Gap.Geometry.CommonAngularCurvatureTime
public import Gap.Angular.ActualW20CurvatureReal

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 1650000 in
theorem physical_curvature_pareto_real (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L) {G H : Amb n → ℝ} (hG : Charge G) (hH : Charge H) :
    let f z := physicalAngularCurvature hn ρ A 0 (min (z*t) L) G H
    IntegrableOn (fun z => (96/z^97)*f z) (Ioi (1:ℝ)) ∧
      (∫ z in Ioi (1:ℝ),(96/z^97)*f z) =
        ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H := by
  intro f
  let P (z : ℝ) := 96/z^97
  let μ := volume.restrict (Ioi (1:ℝ))
  let D := (((n:ℝ)+1)/n)
  let N := (n:ℝ)+1
  let Sg := ρ*G
  let Sh := ρ*H
  let Tg x := tensorCoordinates (normalChargeTensor ρ A G x)
  let Th x := tensorCoordinates (normalChargeTensor ρ A H x)
  let q z := min (z*t) L
  let KT z := physicalRotationTimePair angularTensorAction hn 0 (q z) Tg Th
  let KS z := physicalRotationTimePair angularScalarAction hn 0 (q z) Sg Sh
  have hSgL : MemLp Sg 2 (round n) := charge_memLp ((rho_charge p pair).mul hG)
  have hShL : MemLp Sh 2 (round n) := charge_memLp ((rho_charge p pair).mul hH)
  have hTgL : MemLp Tg 2 (round n) := normalChargeCoordinates_memLp hn pair p hG
  have hThL : MemLp Th 2 (round n) := normalChargeCoordinates_memLp hn pair p hH
  obtain ⟨hT,hTe⟩ := physical_rotation_pair_pareto angularTensorAction angularTensorAction_continuous.measurable
    angularTensorAction_isometry hn ht hL hTgL hThL
  obtain ⟨hS,hSe⟩ := physical_rotation_pair_pareto angularScalarAction angularScalarAction_continuous.measurable
    angularScalarAction_isometry hn ht hL hSgL hShL
  have hF : (fun z => P z*f z) = fun z => D*(P z*KT z-(P z*KS z)/N) := by
    funext z
    change P z*(D*(KT z-KS z/N)) = _
    ring
  change Integrable (fun z => P z*f z) μ ∧ (∫ z,P z*f z ∂μ) = _
  rw [hF]
  have hTi : Integrable (fun z => P z*KT z) μ := hT
  have hSi : Integrable (fun z => P z*KS z) μ := hS
  refine ⟨(hTi.sub (hSi.div_const _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hTi (hSi.div_const _),integral_div]
  let fT l := physicalRotationHeatPair angularTensorAction hn l Tg Th
  let fS l := physicalRotationHeatPair angularScalarAction hn l Sg Sh
  let J := volume.restrict (Ioo 0 L)
  have hfT : Integrable fT J := by
    have he := weakRotationVolumePair_interval_integrable hn hL.le angularTensorAction
      angularTensorAction_continuous.measurable angularTensorAction_isometry (hTgL.toLp Tg) (hThL.toLp Th)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le,IntegrableOn,← restrict_Ioo_eq_restrict_Ioc] at he
    exact he.congr (ae_of_all _ fun l => weakRotationVolumePair_eq angularTensorAction
      angularTensorAction_continuous.measurable angularTensorAction_isometry _ hTgL.coeFn_toLp hThL.coeFn_toLp)
  have hfS : Integrable fS J := by
    have he := weakRotationVolumePair_interval_integrable hn hL.le angularScalarAction
      angularScalarAction_continuous.measurable angularScalarAction_isometry (hSgL.toLp Sg) (hShL.toLp Sh)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le,IntegrableOn,← restrict_Ioo_eq_restrict_Ioc] at he
    exact he.congr (ae_of_all _ fun l => weakRotationVolumePair_eq angularScalarAction
      angularScalarAction_continuous.measurable angularScalarAction_isometry _ hSgL.coeFn_toLp hShL.coeFn_toLp)
  have hK : ∀ᵐ l ∂J, ‖timeKernel t l‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hl₀ : l ∈ Ioo (0:ℝ) L := hl
    rw [Real.norm_of_nonneg (show 0 ≤ timeKernel t l from
      le_min zero_le_one (pow_nonneg (div_nonneg ht.le hl₀.1.le) _))]
    exact min_le_left _ _
  have hTK : AEStronglyMeasurable (timeKernel t) J := by unfold timeKernel; fun_prop
  have hTKi := hfT.bdd_mul hTK hK
  have hSKi := hfS.bdd_mul hTK hK
  change D*((∫ z,P z*KT z ∂μ)-(∫ z,P z*KS z ∂μ)/N) = _
  rw [show (∫ z,P z*KT z ∂μ) = ∫ l,timeKernel t l*fT l ∂J from hTe,
    show (∫ z,P z*KS z ∂μ) = ∫ l,timeKernel t l*fS l ∂J from hSe,
    ← integral_div,← integral_sub hTKi (hSKi.div_const _),← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun l => by unfold actualAngularCurvature fT fS D N Tg Th Sg Sh; ring

end YauGap.Geometry
