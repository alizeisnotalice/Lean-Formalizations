module

public import Gap.Geometry.TensorLieEnergyBound
public import Gap.Geometry.RoughHeatLieCommutation
public import Gap.Geometry.RoundRoughFirstDerivativeBound

/-! # Dimension-free second derivative smoothing for genuine rough tensor heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

private theorem tensorLieDerivative_symmetric (a b : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V y v⟫_ℝ = ⟪v,V y u⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n) :
    ⟪u,tensorLieDerivative (planeKilling a b) V x v⟫_ℝ =
      ⟪v,tensorLieDerivative (planeKilling a b) V x u⟫_ℝ := by
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let R := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) u)
  let g := fun t => coordinateRotation a b t
  have hD := coordinateRotation_tensor_derivative_zero a b x hV
  have h₁ := L.hasFDerivAt.comp_hasDerivAt 0 hD
  have h₂ := R.hasFDerivAt.comp_hasDerivAt 0 hD
  have he : (fun t => L (rotateTensor (g t) V x)) = fun t => R (rotateTensor (g t) V x) := by
    funext t
    change ⟪u,rotateTensor (g t) V x v⟫_ℝ = ⟪v,rotateTensor (g t) V x u⟫_ℝ
    rw [rotateTensor_pair,rotateTensor_pair]
    exact hSym _ ((Unitary.norm_map (g t) x).trans hx) _ _
  change HasDerivAt (fun t => L (rotateTensor (g t) V x)) _ 0 at h₁
  change HasDerivAt (fun t => R (rotateTensor (g t) V x)) _ 0 at h₂
  rw [he] at h₁
  exact h₁.unique h₂

private theorem tensorLieDerivative_eqOn_round (hn : 0 < n) (a b : Amb n)
    {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y = W y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorLieDerivative (planeKilling a b) V x = tensorLieDerivative (planeKilling a b) W x := by
  unfold tensorLieDerivative
  rw [he x hx,fderiv_eqOn_round_tangent hn hV hW he hx (planeKilling_tangent a b x)]

private theorem tensorGradientSq_congr_round (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y = W y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorGradientSq V x = tensorGradientSq W x := by
  unfold tensorGradientSq
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [covDTensor_eqOn_round hn hV hW he hx]

private theorem roughHeat_first_with_mass (hn : 2 ≤ n)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/2)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V y v⟫_ℝ = ⟪v,V y u⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    let U := roundRoughHeat (by omega : 0 < n) (Real.toNNReal s) V
    let F := heatApply (Heat.kernel n) s (fun y => hsSq (V y)) x
    hsSq (U x) ≤ F ∧ tensorGradientSq U x ≤ (Real.exp 6/(2*s))*F := by
  have hn0 : 0 < n := by omega
  let U := roundRoughHeat hn0 (Real.toNNReal s) V
  let F := heatApply (Heat.kernel n) s (fun y => hsSq (V y)) x
  let G := tensorGradientSq U x
  have h := roundRoughHeat_gradient_variance hn hs hV hTan hSym hx
  change 2*s*Real.exp (-12*s)*G ≤ F-hsSq (U x) at h
  have h0 : 0 ≤ 2*s*Real.exp (-12*s)*G := by
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (tensorGradientSq_nonneg U x)
  have hM : hsSq (U x) ≤ F := by linarith only [h,h0]
  refine ⟨hM,?_⟩
  have hF : 0 ≤ F := (sq_nonneg (‖tensorCoordinates (U x)‖)).trans hM
  have hh : 2*s*Real.exp (-12*s)*G ≤ F := h.trans (sub_le_self _ (sq_nonneg _))
  have he : Real.exp (12*s)*Real.exp (-12*s) = 1 := by
    rw [← Real.exp_add,show 12*s + -12*s=0 by ring,Real.exp_zero]
  have h₂ : (2*s)*G ≤ Real.exp (12*s)*F := calc
    _ = Real.exp (12*s)*(2*s*Real.exp (-12*s)*G) := by
      calc
        _ = (Real.exp (12*s)*Real.exp (-12*s))*((2*s)*G) := by rw [he,one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 12*s ≤ 6 by linarith)) hF)
  change G ≤ (Real.exp 6/(2*s))*F
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm G (2*s)]
  exact h₃

private theorem heatApply_tensorLieEnergy (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    heatApply (Heat.kernel n) s (tensorLieEnergy V) x =
      (1/(2*(n : ℝ))) * ∑ i, ∑ j,
        heatApply (Heat.kernel n) s
          (fun y => hsSq (tensorLieDerivative (planeKilling (e i) (e j)) V y)) x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := Heat.kernel n s x
  let F := fun i j y => hsSq (tensorLieDerivative (planeKilling (e i) (e j)) V y)
  let β : ℝ := 1/(2*(n : ℝ))
  let k : Amb n × Amb n → ℝ := fun p => Heat.kernel n s p.1 p.2
  let i : Amb n → Amb n × Amb n := fun y => (x,y)
  have hk : Continuous k := ((Heat.actual_heat_kernel hn).1 s hs).continuous
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hK : Continuous K := Continuous.comp (g := k) (f := i) hk hi
  have hF (i j) : Continuous (F i j) := by
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    exact (J.continuous.comp (tensorLieDerivative_contDiff _ hV).continuous).norm.pow 2
  have hI (i j) : Integrable (fun y => K y * F i j y) (round n) :=
    round_integrable_of_continuous (hK.mul (hF i j))
  simp only [heatApply,ite_eq_right hs.ne']
  change (∫ y, K y * (β*∑ i, ∑ j, F i j y) ∂round n) =
    β * ∑ i, ∑ j, ∫ y, K y * F i j y ∂round n
  calc
    _ = β * ∫ y, ∑ i, ∑ j, K y * F i j y ∂round n := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [← Finset.mul_sum,mul_left_comm]
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      simp_rw [integral_finsetSum Finset.univ (fun j _ => hI _ j)]

/-- The dimension-free Hilbert--Schmidt tensor Hessian estimate in (T15),
for the same true rough semigroup, valid for every positive t at most one. -/
theorem roundRoughHeat_hessian_sup (hn : 2 ≤ n) {t M : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hM : 0 ≤ M)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V y v⟫_ℝ = ⟪v,V y u⟫_ℝ)
    (hBound : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ‖tensorCoordinates (V y)‖ ≤ M)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    Real.sqrt (tensorHessianSq (roundRoughHeat (by omega : 0 < n) (Real.toNNReal t) V) x)
      ≤ (Real.exp 6 + 4)*M/t := by
  have hn0 : 0 < n := by omega
  let s : ℝ := t/2
  have hs : 0 < s := half_pos ht
  have hs1 : s ≤ 1/2 := by dsimp [s]; linarith
  have hsz : 2*s = t := by dsimp [s]; ring
  let U := roundRoughHeat hn0 (Real.toNNReal s) V
  let W := roundRoughHeat hn0 (Real.toNNReal t) V
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let R := fun i j => tensorLieDerivative (K i j) U
  let C : ℝ := Real.exp 6
  let B : ℝ := (C+4)*(M^2)/t
  let β : ℝ := 1/(2*(n : ℝ))
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hC : 0 < C := Real.exp_pos _
  have hu : ContDiff ℝ ∞ U := roundRoughHeat_contDiff hn0 _ hV
  have hw : ContDiff ℝ ∞ W := roundRoughHeat_contDiff hn0 _ hV
  have huTan : TangentRoundTensor U := roundRoughHeat_tangent hn0 _ hV hTan hSym
  have huSym (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
      ⟪a,U y b⟫_ℝ = ⟪b,U y a⟫_ℝ := roundRoughHeat_symmetric hn0 _ hV.continuous hy hSym a b
  have hSem (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      W y = roundRoughHeat hn0 (Real.toNNReal s) U y := by
    have h := roundRoughHeat_semigroup hn0 (Real.toNNReal s) (Real.toNNReal s) hV hy
    rw [← Real.toNNReal_add hs.le hs.le, show s+s=t by linarith] at h
    exact h
  have hP (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      heatApply (Heat.kernel n) s (fun z => hsSq (V z)) y ≤ M^2 := by
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    have hc : Continuous (fun z => hsSq (V z)) := (J.continuous.comp hV.continuous).norm.pow 2
    have h := round_heatKernel_apply_abs_le (Heat.actual_heat_kernel hn0) hc (M^2)
      (fun z hz => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBound z hz) 2) hs.le hy
    exact (le_abs_self _).trans h
  have hBoundLie (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : |tensorLieEnergy U y| ≤ B := by
    have h₀ := roughHeat_first_with_mass hn hs hs1 hV hTan hSym hy
    have hnorm : hsSq (U y) ≤ M^2 := h₀.1.trans (hP y hy)
    have hgrad : tensorGradientSq U y ≤ (C/t)*M^2 := by
      have h := h₀.2.trans (mul_le_mul_of_nonneg_left (hP y hy) (by positivity))
      rwa [hsz] at h
    have hL := tensorLieEnergy_le hn0 hu huTan hy (huSym y hy)
    have hnon : 0 ≤ tensorLieEnergy U y :=
      mul_nonneg hβ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg hnon]
    have hM2 : M^2 ≤ M^2/t := (le_div_iff₀ ht).mpr
      (mul_le_of_le_one_right (sq_nonneg _) ht1)
    calc
      _ ≤ tensorGradientSq U y + 4*hsSq (U y) := hL
      _ ≤ (C/t)*M^2 + 4*(M^2/t) := by linarith only [hgrad,hnorm,hM2]
      _ = B := by dsimp only [B]; ring
  have hCont : Continuous (tensorLieEnergy U) := by
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (J.continuous.comp (tensorLieDerivative_contDiff (K i j) hu).continuous).norm.pow 2).const_mul β
  let P := heatApply (Heat.kernel n) s (tensorLieEnergy U) x
  have hTotal : P ≤ B := (le_abs_self _).trans
    (round_heatKernel_apply_abs_le (Heat.actual_heat_kernel hn0) hCont B hBoundLie hs.le hx)
  have hFiber (i j) : tensorGradientSq (tensorLieDerivative (K i j) W) x ≤
      (C/t)*heatApply (Heat.kernel n) s (fun y => hsSq (R i j y)) x := by
    let g := K i j
    have hR : ContDiff ℝ ∞ (R i j) := tensorLieDerivative_contDiff g hu
    have heT (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
        tensorLieDerivative g W y = roundRoughHeat hn0 (Real.toNNReal s) (R i j) y := calc
      _ = tensorLieDerivative g (roundRoughHeat hn0 (Real.toNNReal s) U) y :=
        tensorLieDerivative_eqOn_round hn0 _ _ hw (roundRoughHeat_contDiff hn0 _ hu) hSem hy
      _ = _ := tensorLieDerivative_roundRoughHeat hn0 _ _ _ hu huTan huSym hy
    have heG := tensorGradientSq_congr_round hn0 (tensorLieDerivative_contDiff g hw)
      (roundRoughHeat_contDiff hn0 _ hR) heT hx
    have hRtan : TangentRoundTensor (R i j) := tensorLieDerivative_tangent_planar _ _ hu huTan
    have hRs (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
        ⟪a,R i j y b⟫_ℝ = ⟪b,R i j y a⟫_ℝ := tensorLieDerivative_symmetric _ _ hu huSym hy a b
    have hh := (roughHeat_first_with_mass hn hs hs1 hR hRtan hRs hx).2
    rwa [← heG,hsz] at hh
  have hSum : tensorLieGradientEnergy W x ≤ (C/t)*P := by
    have hS := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+2)))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+2)))) => hFiber i j))
    simp_rw [← Finset.mul_sum] at hS
    have h := mul_le_mul_of_nonneg_left hS hβ
    have hP₁ := heatApply_tensorLieEnergy hn0 hs hu x
    change P = β * ∑ i, ∑ j, heatApply (Heat.kernel n) s (fun y => hsSq (R i j y)) x at hP₁
    rw [mul_left_comm β (C/t),← hP₁] at h
    exact h
  have hG := (tensorHessianSq_le_tensorLieGradientEnergy hn0 hw hx).trans
    (hSum.trans (mul_le_mul_of_nonneg_left hTotal (by positivity)))
  have hGG : tensorHessianSq W x ≤ (((C+4)*M)/t)^2 := by
    refine hG.trans ?_
    dsimp only [B]
    have hD : 0 < t^2 := sq_pos_of_pos ht
    rw [div_pow]
    apply (le_div_iff₀ hD).mpr
    have he : (C/t*((C+4)*M^2/t))*t^2 = C*(C+4)*M^2 := by field_simp
    rw [he]
    nlinarith only [mul_nonneg (show 0 ≤ C+4 by linarith) (sq_nonneg M)]
  have hN : 0 ≤ tensorHessianSq W x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (by positivity) ht.le)).mp
  rw [Real.sq_sqrt hN]
  exact hGG

end YauGap.Geometry
