module

public import Gap.Angular.TensorMetricDerivative
public import Gap.Angular.CorrectedChargePairings

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem divS_smul_field (hn : 0 < n) {g : Amb n → ℝ} {Y : Amb n → Amb n}
    (hg : ContDiff ℝ ∞ g) (hY : ContDiff ℝ ∞ Y) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (hTan : ⟪Y x,x⟫_ℝ = 0) :
    divS (fun y ↦ g y • Y y) x = g x * divS Y x + fderiv ℝ g x (Y x) := by
  let P := proj x
  have hPY : P (Y x) = Y x := by
    have he : ⟪x,Y x⟫_ℝ = 0 := (real_inner_comm _ _).trans hTan
    rw [proj_apply,he,zero_smul,smul_zero,sub_zero]
  have hR : (P.comp (((fderiv ℝ g x).smulRight (Y x)).comp P)).toLinearMap =
      ((fderiv ℝ g x).comp P).toLinearMap.smulRight (Y x) := by
    ext1 u
    change P (fderiv ℝ g x (P u) • Y x) = fderiv ℝ g x (P u) • Y x
    rw [map_smul,hPY]
  unfold divS covD
  rw [fderiv_fun_smul (hg.differentiable (by simp) x) (hY.differentiable (by simp) x),
    ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,ContinuousLinearMap.toLinearMap_add,
    map_add,hR,LinearMap.trace_smulRight,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul,map_smul]
  change _ + (fderiv ℝ g x) (P (Y x)) = _
  rw [hPY]
  rfl

theorem divS_projected_const (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    divS (fun y ↦ proj y v) x = -(((n : ℝ)+1) / n) * ⟪x,v⟫_ℝ := by
  let L := innerSL ℝ v
  have hF : ContDiff ℝ ∞ (fun y ↦ L y) := L.contDiff
  have hGrad : gradient (fun y ↦ L y) = fun _ ↦ v := by
    funext y
    unfold gradient
    rw [show (fun y ↦ L y) = (L : Amb n → ℝ) from rfl,L.fderiv]
    exact (toDual ℝ (Amb n)).symm_apply_apply v
  have hH := hessS_apply hn hx hF
  simp only [hGrad,fderiv_const_apply,zero_apply,map_zero,zero_sub] at hH
  have hEnd : hessS (fun y ↦ L y) x = (-((n : ℝ)⁻¹ * ⟪x,v⟫_ℝ)) • proj x := by
    ext1 u
    rw [hH]
    exact (neg_smul _ _).symm
  have hG : gradS (fun y ↦ L y) = fun y ↦ proj y v := by
    unfold gradS
    simp only [hGrad]
  rw [← hG]
  change LinearMap.trace ℝ (Amb n) (hessS (fun y ↦ L y) x).toLinearMap = _
  rw [hEnd,ContinuousLinearMap.toLinearMap_smul,map_smul,trace_proj hn hx,smul_eq_mul]
  ring

theorem roundTensorPair_roughLaplacian (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) :
    roundTensorPair n V (roughLapTensor V) = -(∫ x, roundTensorCovEnergy V x ∂round n) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D i := fun x : Amb n ↦ covDTensor V x (b i)
  let F i := fun x ↦ ⟪tensorCoordinates (V x),tensorCoordinates (D i x)⟫_ℝ
  let X i := fun x : Amb n ↦ proj x (b i)
  let Φ i := fun x : Amb n ↦ F i x • X i x
  let μ := round n
  have hD (i : Fin (n+2)) : ContDiff ℝ ∞ (D i) := covDTensor_contDiff hV contDiff_const
  let T : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hF (i : Fin (n+2)) : ContDiff ℝ ∞ (F i) :=
    (T.contDiff.comp hV).inner ℝ (T.contDiff.comp (hD i))
  have hX (i : Fin (n+2)) : ContDiff ℝ ∞ (X i) := contDiff_proj.clm_apply contDiff_const
  have hΦ (i : Fin (n+2)) : ContDiff ℝ ∞ (Φ i) := (hF i).smul (hX i)
  have hSt (i : Fin (n+2)) : ∫ x, divS (Φ i) x ∂μ = 0 :=
    integral_divS_eq_zero hn (hΦ i) (fun x hx ↦ by
      change ⟪F i x • proj x (b i),x⟫_ℝ = 0
      rw [real_inner_smul_left,proj_tangent hn hx,mul_zero])
  have hVol := isotropic_round_stress hn
  have hIZ (i : Fin (n+2)) : Integrable (divS (Φ i)) μ := hVol.integrable (contDiff_divS (hΦ i)).continuous
  have hTotal : ∫ x, (∑ i, divS (Φ i) x) ∂μ = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ hIZ i)]
    simp only [hSt,Finset.sum_const_zero]
  have hR (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : (∑ i, ⟪x,b i⟫_ℝ * F i x) = 0 := by
    let M : Amb n →ₗ[ℝ] End n :=
      { toFun := covDTensor V x
        map_add' := covDTensor_add_slot V x
        map_smul' := fun a u ↦ covDTensor_smul_slot V x u a }
    have he : (∑ i, ⟪x,b i⟫_ℝ • D i x) = 0 := by
      change (∑ i, ⟪x,b i⟫_ℝ • M (b i)) = 0
      have hM : M (∑ i, ⟪x,b i⟫_ℝ • b i) = ∑ i, ⟪x,b i⟫_ℝ • M (b i) := by
        simp only [map_sum,map_smul]
      rw [← hM]
      have hB : (∑ i, ⟪x,b i⟫_ℝ • b i) = x :=
        (Finset.sum_congr rfl (fun i _ ↦ congrArg (fun c : ℝ ↦ c • b i)
          (real_inner_comm _ _))).trans (b.sum_repr' x)
      rw [hB]
      change covDTensor V x x = 0
      unfold covDTensor
      simp only [proj_position_zero hn hx,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
    change (∑ i, ⟪x,b i⟫_ℝ * ⟪tensorCoordinates (V x),tensorCoordinates (D i x)⟫_ℝ) = 0
    simp only [← real_inner_smul_right,← map_smul,← inner_sum,← map_sum,he,map_zero,inner_zero_right]
  have hPoint : (fun x ↦ ∑ i, divS (Φ i) x) =ᵐ[μ] fun x ↦
      roundTensorCovEnergy V x + ⟪tensorCoordinates (V x),tensorCoordinates (roughLapTensor V x)⟫_ℝ := by
    filter_upwards [round_support n] with x hx
    have hEach (i : Fin (n+2)) : divS (Φ i) x =
        -(((n : ℝ)+1)/n) * (⟪x,b i⟫_ℝ*F i x) +
          (hsSq (D i x) + ⟪tensorCoordinates (V x),tensorCoordinates (covDTensor (D i) x (b i))⟫_ℝ) := by
      rw [show Φ i = fun y ↦ F i y • X i y from rfl,
        divS_smul_field hn (hF i) (hX i) hx (proj_tangent hn hx (b i)),
        divS_projected_const hn hx]
      have hDer := tensor_inner_metric_derivative hV (hD i) (b i) (hTan x hx)
        (covDTensor_has_tangent_slots hn V hx (b i))
      change fderiv ℝ (F i) x (X i x) = _ at hDer
      rw [hDer]
      change _ = _
      rw [real_inner_self_eq_norm_sq]
      unfold hsSq
      ring
    simp only [hEach,Finset.sum_add_distrib,← Finset.mul_sum,hR x hx,mul_zero,zero_add]
    unfold roundTensorCovEnergy roughLapTensor
    simp only [map_sum,inner_sum]
    rfl
  rw [integral_congr_ae hPoint, integral_add (hVol.integrable (continuous_roundTensorCovEnergy hV))
    (hVol.integrable (continuous_tensorPair hV.continuous (roughLapTensor_contDiff hV).continuous))] at hTotal
  unfold roundTensorPair
  linarith only [hTotal]

end YauGap.Geometry
