module

public import Gap.Angular.ParetoRotationPair
public import Gap.Angular.W16PhysicalPair
public import Gap.Moving.ActualAngularCurvatureBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ G H : Amb n → ℝ} {A : Amb n → End n} {dG dH : Amb n → Amb n}

set_option maxHeartbeats 1100000 in
/-- The signed average of W20 at a fixed outer time. The two weak
mixed terms are the actual weighted scalar heat-gradient pairings. -/
theorem signed_pareto_angular_W20 (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (hG : VolumeHOne G dG) (hH : VolumeHOne H dH) (hGc : Charge G) (hHc : Charge H)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {F₃ F₁ : ℝ → ℝ}
    (hF : ∀ z ∈ Ioi (1:ℝ),
      let μ := rotationTimeMixture hn 0 (min (z*t) L)
      F₃ z = angularRankThreePair μ (angularCurlSource h (volumeHOneAngularJet hG))
        (angularCurlSource h (volumeHOneAngularJet hH)) ∧
      F₁ z = angularVectorPair μ (angularCurrentSource h (volumeHOneAngularJet hG))
        (angularCurrentSource h (volumeHOneAngularJet hH))) :
    let J₃ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₃ z
    let J₁ := ∫ z in Ioi (1:ℝ),(96/z^97)*F₁ z
    let JG := ∫ x,⟪dG x,A x (stressHeatPrimitiveGradient (weighted ρ) H t L x)⟫_ℝ ∂weighted ρ
    let JH := ∫ x,⟪dH x,A x (stressHeatPrimitiveGradient (weighted ρ) G t L x)⟫_ℝ ∂weighted ρ
    let K := ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H
    (∫ z in Ioi (1:ℝ),(96/z^97)*RoundNormal.angularI n hn ρ A (min (z*t) L) (G ∘ radial n) (H ∘ radial n)) =
      RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n)+(1/2)*J₃+J₁-JG-JH+K := by
  let P (z : ℝ) := 96/z^97
  let μ := volume.restrict (Ioi (1:ℝ))
  let C := (1/2:ℝ)
  let D := (((n:ℝ)+1)/n)
  let N := (n:ℝ)+1
  let Rg x := ρ x • A x (dG x)
  let Rh x := ρ x • A x (dH x)
  let Ug := angularWeakGradient ρ G dG
  let Uh := angularWeakGradient ρ H dH
  let Sg := ρ*G
  let Sh := ρ*H
  let Tg x := tensorCoordinates (normalChargeTensor ρ A G x)
  let Th x := tensorCoordinates (normalChargeTensor ρ A H x)
  let Cg := angularWeakCurl ρ G A dG
  let Ch := angularWeakCurl ρ H A dH
  let q z := min (z*t) L
  let B₀ := RoundNormal.angularI n hn ρ A 0 (G ∘ radial n) (H ∘ radial n)
  let B z := RoundNormal.angularI n hn ρ A (q z) (G ∘ radial n) (H ∘ radial n)
  let K₃ z := physicalRotationTimePair angularRankThreeAction hn 0 (q z) Cg Ch
  let K₁ z := physicalRotationTimePair angularVectorAction hn 0 (q z) Rg Rh
  let M₁ z := physicalRotationTimePair angularVectorAction hn 0 (q z) Rg Uh
  let M₂ z := physicalRotationTimePair angularVectorAction hn 0 (q z) Rh Ug
  let KT z := physicalRotationTimePair angularTensorAction hn 0 (q z) Tg Th
  let KS z := physicalRotationTimePair angularScalarAction hn 0 (q z) Sg Sh
  obtain ⟨hSg,hUg,hTg,hRg,hCg⟩ := volumeHOneAngularJet_representatives h hG
  obtain ⟨hSh,hUh,hTh,hRh,hCh⟩ := volumeHOneAngularJet_representatives h hH
  have hSgL : MemLp Sg 2 (round n) := (memLp_congr_ae hSg).1 (Lp.memLp _)
  have hShL : MemLp Sh 2 (round n) := (memLp_congr_ae hSh).1 (Lp.memLp _)
  have hTgL : MemLp Tg 2 (round n) := (memLp_congr_ae hTg).1 (Lp.memLp _)
  have hThL : MemLp Th 2 (round n) := (memLp_congr_ae hTh).1 (Lp.memLp _)
  have hUgL : MemLp Ug 2 (round n) := (memLp_congr_ae hUg).1 (Lp.memLp _)
  have hUhL : MemLp Uh 2 (round n) := (memLp_congr_ae hUh).1 (Lp.memLp _)
  have hRgL : MemLp Rg 2 (round n) := (memLp_congr_ae hRg).1 (Lp.memLp _)
  have hRhL : MemLp Rh 2 (round n) := (memLp_congr_ae hRh).1 (Lp.memLp _)
  have hCgL : MemLp Cg 2 (round n) := (memLp_congr_ae hCg).1 (Lp.memLp _)
  have hChL : MemLp Ch 2 (round n) := (memLp_congr_ae hCh).1 (Lp.memLp _)
  have h₃ := (physical_rotation_pair_pareto angularRankThreeAction angularRankThreeAction_continuous.measurable
    angularRankThreeAction_isometry hn ht hL hCgL hChL).1
  have h₁ := (physical_rotation_pair_pareto angularVectorAction angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn ht hL hRgL hRhL).1
  have hM₁ := (physical_rotation_pair_pareto angularVectorAction angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn ht hL hRgL hUhL).1
  have hM₂ := (physical_rotation_pair_pareto angularVectorAction angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn ht hL hRhL hUgL).1
  obtain ⟨hT,hTe⟩ := physical_rotation_pair_pareto angularTensorAction angularTensorAction_continuous.measurable
    angularTensorAction_isometry hn ht hL hTgL hThL
  obtain ⟨hS,hSe⟩ := physical_rotation_pair_pareto angularScalarAction angularScalarAction_continuous.measurable
    angularScalarAction_isometry hn ht hL hSgL hShL
  have hF₃ (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : K₃ z = F₃ z := by
    unfold K₃ physicalRotationTimePair
    exact (weakRotationVolumePair_eq angularRankThreeAction angularRankThreeAction_continuous.measurable
      angularRankThreeAction_isometry _ hCg hCh).symm.trans (hF z hz).1.symm
  have hF₁ (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : K₁ z = F₁ z := by
    unfold K₁ physicalRotationTimePair
    exact (weakRotationVolumePair_eq angularVectorAction angularVectorAction_continuous.measurable
      angularVectorAction_isometry _ hRg hRh).symm.trans (hF z hz).2.symm
  have hPt (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : P z*B z =
      P z*B₀ + C*(P z*K₃ z)+P z*K₁ z-P z*M₁ z-P z*M₂ z+D*(P z*KT z-(P z*KS z)/N) := by
    have hz₀ : 0 < z := zero_lt_one.trans hz
    have hq : 0 ≤ q z := le_min (mul_nonneg hz₀.le ht.le) hL.le
    have he := physical_angular_heat_time_identity hn h hG hH hq
    rw [physicalAngularBoundary_eq_angularI hn p h (q z) hGc hHc,
      physicalAngularBoundary_eq_angularI hn p h 0 hGc hHc] at he
    change B z-B₀ = C*K₃ z+K₁ z-M₁ z-M₂ z+D*(KT z-KS z/N) at he
    have he' : B z = B₀+C*K₃ z+K₁ z-M₁ z-M₂ z+D*(KT z-KS z/N) := by linarith only [he]
    rw [he']
    ring
  have hCurv :
      D*((∫ z,P z*KT z ∂μ)-(∫ z,P z*KS z ∂μ)/N) =
        ∫ l in Ioo 0 L,timeKernel t l*actualAngularCurvature (ρ := ρ) (A := A) hn l G H := by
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
  change (∫ z,P z*B z ∂μ) = B₀+C*(∫ z,P z*F₃ z ∂μ)+(∫ z,P z*F₁ z ∂μ)-_-_+_
  have hpB : Integrable (fun z => P z*B₀) μ := movingPareto_density_integrable.mul_const _
  have hpT : Integrable (fun z => P z*KT z) μ := hT
  have hpS : Integrable (fun z => P z*KS z) μ := hS
  have hp₃ : Integrable (fun z => P z*K₃ z) μ := h₃
  have hp₁ : Integrable (fun z => P z*K₁ z) μ := h₁
  have hpM₁ : Integrable (fun z => P z*M₁ z) μ := hM₁
  have hpM₂ : Integrable (fun z => P z*M₂ z) μ := hM₂
  have hpL₃ := hpB.add (hp₃.const_mul C)
  have hpL₁ := hpL₃.add hp₁
  have hpL₂ := hpL₁.sub hpM₁
  have hpL := hpL₂.sub hpM₂
  have hpR₀ := hpT.sub (hpS.div_const N)
  have hpR := hpR₀.const_mul D
  have hDecomp := integral_add hpL hpR
  have hLeft := integral_sub hpL₂ hpM₂
  have hLeft₂ := integral_sub hpL₁ hpM₁
  have hLeft₁ := integral_add hpL₃ hp₁
  have hLeft₃ := integral_add hpB (hp₃.const_mul C)
  have hRight := integral_sub hpT (hpS.div_const N)
  simp only [Pi.add_apply,Pi.sub_apply] at hDecomp hLeft hLeft₂ hLeft₁ hLeft₃ hRight
  have hAE : ∀ᵐ z ∂μ, z ∈ Ioi (1:ℝ) := ae_restrict_mem measurableSet_Ioi
  rw [integral_congr_ae (hAE.mono hPt),hDecomp,hLeft,hLeft₂,hLeft₁,hLeft₃,
    integral_mul_const,integral_const_mul,integral_const_mul,hRight,integral_div,hCurv,
    show (∫ z,P z ∂μ) = 1 from movingPareto_density_mass,one_mul,
    integral_congr_ae (hAE.mono fun z hz => congrArg (P z * ·) (hF₃ z hz)),
    integral_congr_ae (hAE.mono fun z hz => congrArg (P z * ·) (hF₁ z hz))]
  rw [show (∫ z,P z*M₁ z ∂μ) = _ from physicalAngularTimeForm_moving_mixed_energy hn p h ht hL hG hH hHc,
    show (∫ z,P z*M₂ z ∂μ) = _ from physicalAngularTimeForm_moving_mixed_energy hn p h ht hL hH hG hGc]

end YauGap.Geometry
