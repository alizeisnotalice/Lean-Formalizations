module

public import Gap.Selection.RotationTensorHeatJet
public import Gap.Selection.RotationTensorPairAdjoint
public import Gap.Recovery.RotationTimeKernel

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

def tensorHeatPrimitive (hn : 0 < n) (L : ℝ) (V : Amb n → End n) : Amb n → End n :=
  fun x => ∫ l in 0..L,tensorRotationHeat hn (Real.toNNReal l) V x

theorem tensorHeatPrimitive_smooth (hn : 0 < n) {L : ℝ} (hL₀ : 0 ≤ L)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (tensorHeatPrimitive hn L V) := by
  let W (x : Amb n) (T : End n) := T.adjoint * V (T x) * T
  exact YauGap.Recovery.intervalIntegral_rotationHeat_contDiff (f := W) hn hL₀ (rotationTensor_contDiff_param hV)

theorem roundTensorPair_time_integral {L : ℝ} (hL₀ : 0 ≤ L)
    {U : ℝ → Amb n → End n} (hU : Continuous (Function.uncurry U))
    {V : Amb n → End n} (hV : Continuous V) :
    roundTensorPair n (fun x => ∫ l in 0..L,U l x) V =
      ∫ l in 0..L,roundTensorPair n (U l) V := by
  let ν := volume.restrict (Ioc 0 L)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 L
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  let f (p : Amb n × ℝ) := ⟪J (U p.2 p.1),J (V p.1)⟫_ℝ
  have hc : Continuous f :=
    (J.continuous.comp (hU.comp continuous_swap)).inner (J.continuous.comp (hV.comp continuous_fst))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod ν, p ∈ S ×ˢ Icc 0 L :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod measurableSet_Icc)).mpr
      ((round_support n).mono fun _ hx =>
        (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ⟨mem_sphere_zero_iff_norm.mpr hx,Ioc_subset_Icc_self hr⟩)
  have hi := hc.continuousOn.integrableOn_compact (μ := (round n).prod ν)
    (hS.prod (isCompact_Icc (a := (0:ℝ)) (b := L)))
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem he] at hi
  simp only [roundTensorPair,intervalIntegral.integral_of_le hL₀]
  change _ = ∫ l, ∫ x,f (x,l) ∂round n ∂ν
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    let F := (innerSL ℝ (J (V x))).comp J
    have hC : Continuous (fun l => U l x) := hU.comp (continuous_id.prodMk continuous_const)
    have hUF : Integrable (fun l => U l x) ν := (hC.intervalIntegrable 0 L).1
    have hE : (∫ l,f (x,l) ∂ν) = ∫ l,F (U l x) ∂ν :=
      integral_congr_ae (ae_of_all _ fun l => real_inner_comm _ _)
    change ⟪J (∫ l,U l x ∂ν),J (V x)⟫_ℝ = ∫ l,f (x,l) ∂ν
    rw [hE,F.integral_comp_comm hUF]
    exact real_inner_comm _ _

theorem tensorHeatPrimitive_green (hn : 0 < n) {L : ℝ} (hL₀ : 0 ≤ L)
    {F V : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V) :
    (∫ x,⟪rotationTensorJet (tensorHeatPrimitive hn L F) x,rotationTensorJet V x⟫_ℝ ∂round n) =
      roundTensorPair n F V -
        roundTensorPair n (tensorRotationHeat hn (Real.toNNReal L) F) V := by
  let W l := tensorRotationHeat hn (Real.toNNReal l) F
  let G l := tensorCasimirField (W l)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := tensorRotationHeat_contDiff hn _ hF
  have hWc : Continuous (Function.uncurry W) := tensorRotationHeat_joint_continuous hn hF.continuous
  have hG : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hF
  have hP := tensorHeatPrimitive_smooth hn hL₀ hF
  change (∫ x,⟪rotationTensorJet (tensorHeatPrimitive hn L F) x,rotationTensorJet V x⟫_ℝ ∂round n) = _
  have he (Y Z : Amb n → End n) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
      roundTensorPair n Y (tensorHeatD Z) =
        ∫ x,⟪rotationTensorJet Y x,rotationTensorJet Z x⟫_ℝ ∂round n := by
    rw [roundTensorPair_comm]
    exact (round_rotationTensorJet_green hn hZ hY).trans
      (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _))
  rw [← he _ _ hP hV]
  change roundTensorPair n (fun x => ∫ l in 0..L,W l x) (tensorHeatD V) = _
  have hDv : Continuous (tensorHeatD V) := (tensorCasimirField_contDiff hV).continuous.neg
  rw [roundTensorPair_time_integral hL₀ hWc hDv]
  have hx (l : ℝ) :
      roundTensorPair n (W l) (tensorHeatD V) = -roundTensorPair n (G l) V := by
    have hh := (he _ _ (hW l) hV).trans (round_rotationTensorJet_green hn (hW l) hV).symm
    change _ = roundTensorPair n (tensorHeatD (W l)) V at hh
    rw [hh]
    unfold roundTensorPair tensorHeatD
    simp only [map_neg,inner_neg_left,integral_neg,G]
  simp_rw [hx]
  rw [intervalIntegral.integral_neg,← roundTensorPair_time_integral hL₀ hG hV.continuous]
  have hEq : (fun x => ∫ l in 0..L,G l x) = fun x => W L x - F x :=
    funext (tensor_heat_casimir_primitive hn hF hL₀)
  rw [hEq]
  unfold roundTensorPair
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  have h₁ : Integrable (fun x => ⟪J (W L x),J (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((J.continuous.comp (hW L).continuous).inner (J.continuous.comp hV.continuous))
  have h₂ : Integrable (fun x => ⟪J (F x),J (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((J.continuous.comp hF.continuous).inner (J.continuous.comp hV.continuous))
  simp only [map_sub,inner_sub_left]
  change -(∫ x, ⟪J (W L x),J (V x)⟫_ℝ-⟪J (F x),J (V x)⟫_ℝ ∂round n) =
    (∫ x,⟪J (F x),J (V x)⟫_ℝ ∂round n) - ∫ x,⟪J (W L x),J (V x)⟫_ℝ ∂round n
  rw [integral_sub h₁ h₂,neg_sub]

end YauGap.Selection
