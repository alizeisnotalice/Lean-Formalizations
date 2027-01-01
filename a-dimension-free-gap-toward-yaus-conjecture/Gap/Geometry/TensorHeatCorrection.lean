module

public import Gap.Geometry.TensorDivergence
public import Gap.Geometry.TensorCasimir
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Trace restoration for rotation heat on symmetric tensors -/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

/-- The scalar coefficient in the rough-heat divergence law. -/
def roughDivergenceFactor (n : ℕ) (t : ℝ) : ℝ :=
  let m := (n : ℝ) + 1
  m⁻¹ + (1 - m⁻¹) * Real.exp (2 * m * t / n)

theorem roughDivergenceFactor_initial (n : ℕ) : roughDivergenceFactor n 0 = 1 := by
  simp [roughDivergenceFactor]

theorem roughDivergenceFactor_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (roughDivergenceFactor n)
      ((2 * ((n : ℝ) + 1) / n) * roughDivergenceFactor n t - 2 / n) t := by
  let m := (n : ℝ) + 1
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have h := (((hasDerivAt_id t).const_mul (2 * m / n)).exp.const_mul (1 - m⁻¹)).const_add m⁻¹
  have he : roughDivergenceFactor n = fun z => m⁻¹ + (1 - m⁻¹) * Real.exp ((2 * m / n) * z) := by
    funext z
    simp only [roughDivergenceFactor, m]
    ring_nf
  rw [he]
  simp only [id_eq, mul_one] at h
  convert h using 1
  change 2 * m / n * (m⁻¹ + (1 - m⁻¹) * Real.exp (2 * m / n * t)) - 2 / n = _
  have hu : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  calc
    _ = (2 / n) * (m * m⁻¹) - 2 / n +
        (1 - m⁻¹) * (Real.exp (2 * m / n * t) * (2 * m / n)) := by ring
    _ = _ := by rw [hu, mul_one, sub_self, zero_add]

theorem roughDivergenceFactor_restore (n : ℕ) (t : ℝ) :
    let m := (n : ℝ) + 1
    let q := Real.exp (-(2 * m * t / n))
    q * roughDivergenceFactor n t + (1 - q) * m⁻¹ = 1 := by
  dsimp only [roughDivergenceFactor]
  let m := (n : ℝ) + 1
  let r := (2 * m * t / n : ℝ)
  change Real.exp (-r) * (m⁻¹ + (1 - m⁻¹) * Real.exp r) +
    (1 - Real.exp (-r)) * m⁻¹ = 1
  rw [mul_add, ← mul_assoc (Real.exp (-r)), mul_comm (Real.exp (-r)) (1 - m⁻¹),
    mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ring

variable {n : ℕ}

/-- Isotropic restoration once the rough heat of a symmetric tensor is given. -/
def restoreRotationTrace (t : ℝ) (U : Amb n → End n) (p : Amb n → ℝ) (x : Amb n) : End n :=
  let m := (n : ℝ) + 1
  let q := Real.exp (-(2 * m * t / n))
  q • U x + ((1 - q) * m⁻¹ * p x) • proj x

theorem restoreRotationTrace_trace (hn : 0 < n) (t : ℝ) {U : Amb n → End n}
    {p : Amb n → ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (htr : LinearMap.trace ℝ (Amb n) (U x).toLinearMap = p x) :
    LinearMap.trace ℝ (Amb n) (restoreRotationTrace t U p x).toLinearMap = p x := by
  simp only [restoreRotationTrace, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, trace_proj hn hx, htr, smul_eq_mul]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem fderiv_proj_apply (x u v : Amb n) :
    (fderiv ℝ proj x u : End n) v =
      -(n : ℝ)⁻¹ • (⟪u, v⟫_ℝ • x + ⟪x, v⟫_ℝ • u) := by
  have hLin : HasFDerivAt (fun z : Amb n => ⟪z, v⟫_ℝ) (innerSL ℝ v) x := by
    have he : (fun z : Amb n => ⟪z, v⟫_ℝ) = ⇑(innerSL ℝ v) := funext fun z => real_inner_comm v z
    rw [he]
    exact (innerSL ℝ v).hasFDerivAt
  have hProd := (hLin.smul (hasFDerivAt_id x)).const_smul (n : ℝ)⁻¹
  have hP := (hasFDerivAt_const v x).sub hProd
  have hE : (fun z : Amb n => proj z v) = fun z => v - (n : ℝ)⁻¹ • (⟪z,v⟫_ℝ • z) := by
    funext z
    simp only [proj_apply, smul_smul]
  have hD := fderiv_clm_apply (contDiff_proj.differentiable (by simp) x)
    (differentiableAt_const (c := v) : DifferentiableAt ℝ (fun _ : Amb n => v) x)
  have hDa := congrArg (fun F : Amb n →L[ℝ] Amb n => F u) hD
  change HasFDerivAt (fun z => v - (n : ℝ)⁻¹ • (⟪z,v⟫_ℝ • z)) _ x at hP
  rw [hE, hP.fderiv] at hDa
  have he : fderiv ℝ (fun _ : Amb n => v) x = 0 := congrFun (fderiv_const (𝕜 := ℝ) (E := Amb n) v) x
  rw [he] at hDa
  simp only [zero_sub, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at hDa
  change -((n : ℝ)⁻¹ • (⟪x,v⟫_ℝ • u + ⟪v,u⟫_ℝ • x)) = _ at hDa
  rw [real_inner_comm u v, add_comm (⟪x,v⟫_ℝ • u), ← neg_smul] at hDa
  exact hDa.symm

private theorem divTensor_proj_zero (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor proj x = 0 := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold divTensor
  apply Finset.sum_eq_zero
  intro i hi
  let w := proj x (b i)
  change proj x ((fderiv ℝ proj x w).adjoint w) = 0
  apply ext_inner_right ℝ
  intro z
  rw [inner_zero_left, proj_inner_swap, ContinuousLinearMap.adjoint_inner_left,
    fderiv_proj_apply, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  rw [proj_tangent hn hx (b i), real_inner_comm (proj x z) x, proj_tangent hn hx z]
  ring

/-- The metric term in the rotation formula has divergence equal to the
ordinary spherical derivative of its scalar coefficient. -/
theorem divTensor_scalar_metric (hn : 0 < n) {p : Amb n → ℝ} (hp : ContDiff ℝ ∞ p)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (fun y => p y • proj y) x = gradS p x := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hD := fderiv_smul (hp.differentiable (by simp) x) (contDiff_proj.differentiable (by simp) x)
  have hg := HasGradientAt.hasFDerivAt (DifferentiableAt.hasGradientAt (hp.differentiable (by simp) x))
  have hg' (u : Amb n) : fderiv ℝ p x u = ⟪gradient p x, u⟫_ℝ := by
    rw [hg.fderiv]
    rfl
  have hP (u : Amb n) : (proj x).adjoint (proj x u) = proj x u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, ← proj_inner_swap, proj_idempotent hn hx]
  unfold divTensor
  change (∑ i, proj x ((fderiv ℝ (p • (fun z => proj z)) x (proj x (b i))).adjoint
    (proj x (b i)))) = _
  rw [hD]
  have hStep (u : Amb n) :
      ((p x • fderiv ℝ proj x + (fderiv ℝ p x).smulRight (proj x)) : Amb n →L[ℝ] End n) u =
        p x • fderiv ℝ proj x u + fderiv ℝ p x u • proj x := rfl
  simp only [hStep, map_add, map_smul]
  have hMap (c d : ℝ) (F G : End n) (u : Amb n) :
      proj x ((c • F + d • G) u) = c • proj x (F u) + d • proj x (G u) := by
    change proj x (c • F u + d • G u) = _
    rw [map_add, map_smul, map_smul]
  simp only [hMap]
  change (∑ i, (p x • proj x ((fderiv ℝ proj x (proj x (b i))).adjoint (proj x (b i))) +
    fderiv ℝ p x (proj x (b i)) • proj x ((proj x).adjoint (proj x (b i))))) = _
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  change p x • divTensor proj x + _ = _
  rw [divTensor_proj_zero hn hx, smul_zero, zero_add]
  let g := gradient p x
  have he : (∑ i, fderiv ℝ p x (proj x (b i)) • proj x ((proj x).adjoint (proj x (b i)))) =
      ∑ i, proj x (⟪b i, proj x g⟫_ℝ • b i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg', hP, proj_idempotent hn hx, ← proj_inner_swap x g (b i),
      real_inner_comm (b i) (proj x g), map_smul]
  rw [he, ← map_sum, b.sum_repr']
  exact proj_idempotent hn hx _

theorem divTensor_add_smul {T V : Amb n → End n} (hT : ContDiff ℝ ∞ T)
    (hV : ContDiff ℝ ∞ V) (a b : ℝ) (x : Amb n) :
    divTensor (fun y => a • T y + b • V y) x =
      a • divTensor T x + b • divTensor V x := by
  have hT' := hT.differentiable (by simp) x
  have hV' := hV.differentiable (by simp) x
  have hD := (hT'.hasFDerivAt.const_smul a).add (hV'.hasFDerivAt.const_smul b)
  change HasFDerivAt (fun y => a • T y + b • V y) _ x at hD
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold divTensor
  rw [hD.fderiv, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  let z := proj x (e i)
  change proj x ((a • fderiv ℝ T x z + b • fderiv ℝ V x z).adjoint z) = _
  simp only [map_add, map_smul]
  change proj x (a • ((fderiv ℝ T x z).adjoint z) + b • ((fderiv ℝ V x z).adjoint z)) = _
  rw [map_add, map_smul, map_smul]

/-- The exponential correction and the isotropic term together produce the
stationary divergence law from the rough-heat divergence factor. -/
theorem restoreRotationTrace_divergence (hn : 0 < n) (t : ℝ) {U : Amb n → End n}
    {p : Amb n → ℝ} (hU : ContDiff ℝ ∞ U) (hp : ContDiff ℝ ∞ p)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hRatio : divTensor U x = roughDivergenceFactor n t • gradS p x) :
    divTensor (restoreRotationTrace t U p) x = gradS p x := by
  let m := (n : ℝ) + 1
  let q := Real.exp (-(2 * m * t / n))
  change divTensor (fun y => q • U y + ((1-q) * m⁻¹ * p y) • proj y) x = _
  have hEq : (fun y => q • U y + ((1-q) * m⁻¹ * p y) • proj y) =
      fun y => q • U y + ((1-q) * m⁻¹) • (p y • proj y) := by
    funext y
    rw [smul_smul]
  have hp' : ContDiff ℝ ∞ (fun y => p y • proj y) := hp.smul contDiff_proj
  have hc := roughDivergenceFactor_restore n t
  change q * roughDivergenceFactor n t + (1-q) * m⁻¹ = 1 at hc
  rw [hEq, divTensor_add_smul hU hp', hRatio,
    divTensor_scalar_metric hn hp hx, smul_smul, ← add_smul, hc, one_smul]

/-- Ambient derivative of the polynomial extension of the spherical metric. -/
theorem derivative_round_projection_apply (x u v : Amb n) :
    (fderiv ℝ proj x u : End n) v =
      -(n : ℝ)⁻¹ • (⟪u, v⟫_ℝ • x + ⟪x, v⟫_ℝ • u) :=
  fderiv_proj_apply x u v

end YauGap.Geometry
