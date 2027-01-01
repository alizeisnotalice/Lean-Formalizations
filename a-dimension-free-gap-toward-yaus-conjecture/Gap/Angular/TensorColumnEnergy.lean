module

public import Gap.Angular.TensorColumns

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem sum_column_sq_decomposition {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ι → H) (c : ι → ℝ) (b : H) (h : ∑ i, c i • a i = 0) :
    (∑ i, ‖a i - c i • b‖^2) = (∑ i, ‖a i‖^2) + (∑ i, (c i)^2) * ‖b‖^2 := by
  have hc (i : ι) : ‖a i - c i • b‖^2 =
      ‖a i‖^2 + (c i)^2*‖b‖^2 - 2*⟪c i • a i,b⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [hc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum,
    ← sum_inner,h,inner_zero_left,mul_zero,sub_zero]

theorem hsSq_eq_sum_columns (T : End n) :
    hsSq T = ∑ i, ‖T (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)‖^2 := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [← tensorNormSquared_eq_hsSq]
  unfold Hodge.tensorNormSquared
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, ⟪b j,T (b i)⟫_ℝ^2) = ‖T (b i)‖^2
  simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (T (b i))

private noncomputable def radialColumnCoeff (x : Amb n) (k : Fin (n+2)) : ℝ :=
  ⟪x,EuclideanSpace.basisFun (Fin (n+2)) ℝ k⟫_ℝ / n

private theorem sum_radialColumnCoeff_smul (x : Amb n) :
    (∑ k, radialColumnCoeff x k • EuclideanSpace.basisFun (Fin (n+2)) ℝ k) =
      (n : ℝ)⁻¹ • x := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold radialColumnCoeff
  change (∑ k, (⟪x,b k⟫_ℝ / n) • b k) = _
  simp_rw [div_eq_mul_inv,mul_comm _ ((n : ℝ)⁻¹),← smul_smul, ← Finset.smul_sum]
  rw [show (∑ k, ⟪x,b k⟫_ℝ • b k) = x from by
    calc
      _ = ∑ i, ⟪b i,x⟫_ℝ • b i := Finset.sum_congr rfl (fun i _ ↦
        congrArg (fun r : ℝ ↦ r • b i) (real_inner_comm _ _))
      _ = _ := b.sum_repr' x]

private theorem sum_radialColumnCoeff_sq (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : (∑ k, radialColumnCoeff x k ^ 2) = (n : ℝ)⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he : (∑ k, ⟪x,b k⟫_ℝ^2) = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_left x
  have hp : 0 < (n : ℝ) := by positivity
  unfold radialColumnCoeff
  change (∑ k, (⟪x,b k⟫_ℝ / n)^2) = _
  rw [show (∑ k, (⟪x,b k⟫_ℝ / n)^2) = (∑ k, ⟪x,b k⟫_ℝ^2) / (n : ℝ)^2 from by
    simp_rw [div_pow,div_eq_mul_inv,Finset.sum_mul]]
  rw [he,hx,Real.sq_sqrt hp.le]
  field_simp

noncomputable def roundTensorCovEnergy (W : Amb n → End n) (x : Amb n) : ℝ :=
  ∑ i, hsSq (covDTensor W x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))

theorem sum_tensorColumn_covEnergy (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    (∑ k, hsSq (covD (fun y ↦ W y (EuclideanSpace.basisFun (Fin (n+2)) ℝ k)) x)) =
      roundTensorCovEnergy W x + (n : ℝ)⁻¹ * hsSq (W x) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let c := radialColumnCoeff x
  have hSum (i : Fin (n+2)) : ∑ k, c k • covDTensor W x (b i) (b k) = 0 := by
    rw [← show covDTensor W x (b i) (∑ k, c k • b k) =
      (∑ k, c k • covDTensor W x (b i) (b k)) from by simp only [map_sum,map_smul],
      sum_radialColumnCoeff_smul]
    have hr : proj x x = 0 := by
      have hnR : (n : ℝ) ≠ 0 := by positivity
      rw [proj_apply,real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (by positivity),
        smul_smul,inv_mul_cancel₀ hnR,one_smul,sub_self]
    unfold covDTensor
    simp only [ContinuousLinearMap.comp_apply,map_smul,hr,map_zero,smul_zero]
  have hWproj (i : Fin (n+2)) : W x (proj x (b i)) = W x (b i) := by
    simp only [proj_apply,map_sub,map_smul,(hTan x hx).1,smul_zero,sub_zero]
  change (∑ k, hsSq (covD (fun y ↦ W y (b k)) x)) =
    (∑ i, hsSq (covDTensor W x (b i))) + (n : ℝ)⁻¹ * hsSq (W x)
  simp only [hsSq_eq_sum_columns]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hCol (i : Fin (n+2)) :
      (∑ k, ‖covD (fun y ↦ W y (b k)) x (b i)‖^2) =
        (∑ k, ‖covDTensor W x (b i) (b k)‖^2) + (n : ℝ)⁻¹*‖W x (b i)‖^2 := by
    simp only [tensorColumn_covD hn hW hTan hx,sub_apply,hWproj]
    change (∑ k, ‖covDTensor W x (b i) (b k) - c k • W x (b i)‖^2) = _
    have hc : (∑ k, (c k)^2) = (n : ℝ)⁻¹ := sum_radialColumnCoeff_sq hn hx
    rw [sum_column_sq_decomposition (fun k ↦ covDTensor W x (b i) (b k)) c _ (hSum i),hc]
  change (∑ i, ∑ k, ‖covD (fun y ↦ W y (b k)) x (b i)‖^2) =
    (∑ i, ∑ k, ‖covDTensor W x (b i) (b k)‖^2) + (n : ℝ)⁻¹ * ∑ i, ‖W x (b i)‖^2
  simp only [hCol, Finset.sum_add_distrib, Finset.mul_sum]

theorem sum_tensorColumn_divEnergy (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    (∑ k, (divS (fun y ↦ W y (EuclideanSpace.basisFun (Fin (n+2)) ℝ k)) x)^2) =
      ‖divTensor W x‖^2 + (n : ℝ)⁻¹ * (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2 := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let c := radialColumnCoeff x
  let d := divTensor W x
  let q := LinearMap.trace ℝ (Amb n) (W x).toLinearMap
  have hD : (∑ k, c k • ⟪d,b k⟫_ℝ) = 0 := by
    change (∑ k, c k * ⟪d,b k⟫_ℝ) = 0
    calc
      _ = ∑ k, ⟪d,c k • b k⟫_ℝ := Finset.sum_congr rfl (fun k _ ↦ (real_inner_smul_right _ _ _).symm)
      _ = ⟪d, (n : ℝ)⁻¹ • x⟫_ℝ := by rw [← inner_sum,sum_radialColumnCoeff_smul]
      _ = 0 := by rw [real_inner_smul_right,divTensor_tangent hn W hx,mul_zero]
  change (∑ k, (divS (fun y ↦ W y (b k)) x)^2) = ‖d‖^2 + (n : ℝ)⁻¹*q^2
  simp only [tensorColumn_divS hn hW hTan hx]
  change (∑ k, (⟪d,b k⟫_ℝ - c k * q)^2) = _
  have h := sum_column_sq_decomposition (fun k ↦ ⟪d,b k⟫_ℝ) c q hD
  have hc : (∑ k, (c k)^2) = (n : ℝ)⁻¹ := sum_radialColumnCoeff_sq hn hx
  simp only [Real.norm_eq_abs,sq_abs,smul_eq_mul,hc] at h
  rw [h]
  rw [show (∑ i, ⟪d,b i⟫_ℝ^2) = ‖d‖^2 from by
    simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_left d]

end YauGap.Geometry
