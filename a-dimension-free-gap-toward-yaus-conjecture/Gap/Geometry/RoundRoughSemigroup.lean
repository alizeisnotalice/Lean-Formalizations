module

public import Gap.Geometry.RoundRoughHeat

/-! # Time addition for the geometric rough heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem rotateTensor_scalar_metric (g : TensorRotationGroup n) (p : Amb n → ℝ) (x : Amb n) :
    rotateTensor g (fun y => p y • proj y) x = p ((g : End n) x) • proj x := by
  let G := Unitary.linearIsometryEquiv g
  ext1 v
  rw [rotateTensor_apply]
  change G.symm (p (G x) • proj (G x) (G v)) = p (G x) • proj x v
  rw [map_smul]
  congr 1
  have h := proj_rotate g x v
  change proj (G x) (G v) = G (proj x v) at h
  rw [h, G.symm_apply_apply]

theorem tensorRotationHeat_scalar_metric (hn : 0 < n) (t : NNReal)
    (p : Amb n → ℝ) (x : Amb n) :
    tensorRotationHeat hn t (fun y => p y • proj y) x =
      scalarRotationHeat hn t p x • proj x := by
  unfold tensorRotationHeat scalarRotationHeat
  simp_rw [rotateTensor_scalar_metric]
  exact integral_smul_const _ _

theorem tensorRotationHeat_add_smul (hn : 0 < n) (t : NNReal)
    {V W : Amb n → End n} (hV : Continuous V) (hW : Continuous W) (a b : ℝ) (x : Amb n) :
    tensorRotationHeat hn t (fun y => a • V y + b • W y) x =
      a • tensorRotationHeat hn t V x + b • tensorRotationHeat hn t W x := by
  unfold tensorRotationHeat
  have h (g : TensorRotationGroup n) :
      rotateTensor g (fun y => a • V y + b • W y) x =
        a • rotateTensor g V x + b • rotateTensor g W x := by
    ext1 v
    simp only [rotateTensor_apply]
    change (star g : End n) (a • V ((g : End n) x) ((g : End n) v) +
      b • W ((g : End n) x) ((g : End n) v)) =
      a • (star g : End n) (V ((g : End n) x) ((g : End n) v)) +
      b • (star g : End n) (W ((g : End n) x) ((g : End n) v))
    rw [map_add, map_smul, map_smul]
  have hiV : Integrable (fun g : TensorRotationGroup n => a • rotateTensor g V x)
      (tensorHeatLaw n hn t) := (rotateTensor_integrable hn t hV x).smul a
  have hiW : Integrable (fun g : TensorRotationGroup n => b • rotateTensor g W x)
      (tensorHeatLaw n hn t) := (rotateTensor_integrable hn t hW x).smul b
  simp_rw [h]
  rw [integral_add hiV hiW, integral_smul, integral_smul]

theorem scalarRotationHeat_congr_round (hn : 0 < n) (t : NNReal)
    {p q : Amb n → ℝ} (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → p y = q y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    scalarRotationHeat hn t p x = scalarRotationHeat hn t q x :=
  integral_congr_ae (ae_of_all _ fun g => he _ (by rwa [Unitary.norm_map]))

theorem scalarRotationHeat_semigroup_of_trace (hn : 0 < n) (s t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    scalarRotationHeat hn (s+t) (roundTensorTrace V) x =
      scalarRotationHeat hn t (scalarRotationHeat hn s (roundTensorTrace V)) x := by
  have h := congrArg (fun T : End n => LinearMap.trace ℝ (Amb n) T.toLinearMap)
    (tensorRotationHeat_semigroup hn s t hV x)
  rw [tensorRotationHeat_trace hn _ hV,
    tensorRotationHeat_trace hn t (tensorRotationHeat_continuous hn s hV)] at h
  change _ = scalarRotationHeat hn t (roundTensorTrace (tensorRotationHeat hn s V)) x at h
  rw [show roundTensorTrace (tensorRotationHeat hn s V) =
    scalarRotationHeat hn s (roundTensorTrace V) from funext (tensorRotationHeat_trace hn s hV)] at h
  exact h

/-- Acting at two successive times is the same rough heat on the sphere. -/
theorem roundRoughHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roundRoughHeat hn (s+t) V x = roundRoughHeat hn t (roundRoughHeat hn s V) x := by
  let m : ℝ := (n : ℝ)+1
  let q := fun r : NNReal => Real.exp (2*m*(r : ℝ)/(n : ℝ))
  let W := roundRoughHeat hn s V
  let p := roundTensorTrace V
  let ps := scalarRotationHeat hn s p
  let pst := scalarRotationHeat hn (s+t) p x
  let U := tensorRotationHeat hn (s+t) V x
  let P := proj x
  have hps : Continuous ps := (scalarRotationHeat_contDiff hn _ (contDiff_roundTensorTrace hV)).continuous
  have hq : q (s+t) = q t * q s := by
    change Real.exp (2*m*((s+t : NNReal) : ℝ)/(n : ℝ)) = _
    rw [NNReal.coe_add, ← Real.exp_add]
    congr 1
    ring
  have hpst : scalarRotationHeat hn t ps x = pst :=
    (scalarRotationHeat_semigroup_of_trace hn s t hV.continuous x).symm
  have htr : scalarRotationHeat hn t (roundTensorTrace W) x = pst :=
    (scalarRotationHeat_congr_round hn t (fun _ hy => roundRoughHeat_trace hn s hV.continuous hy) hx).trans hpst
  have hW : W = fun y => q s • tensorRotationHeat hn s V y + ((1-q s)*m⁻¹) • (ps y • proj y) := by
    funext y
    change q s • tensorRotationHeat hn s V y + ((1-q s)*m⁻¹*ps y) • proj y = _
    rw [smul_smul]
  have hM : Continuous (fun y => ps y • proj y) := hps.smul contDiff_proj.continuous
  have hHeat := tensorRotationHeat_add_smul hn t (tensorRotationHeat_continuous hn s hV.continuous)
    hM (q s) ((1-q s)*m⁻¹) x
  have hRot : tensorRotationHeat hn t W x =
      q s • U + (((1-q s)*m⁻¹)*pst) • P := by
    rw [hW,hHeat,tensorRotationHeat_scalar_metric,hpst,smul_smul,
      ← tensorRotationHeat_semigroup hn s t hV.continuous]
  change q (s+t) • U + ((1-q (s+t))*m⁻¹*pst) • P =
    q t • tensorRotationHeat hn t W x + ((1-q t)*m⁻¹*scalarRotationHeat hn t (roundTensorTrace W) x) • P
  rw [htr,hRot,hq,smul_add,smul_smul,smul_smul,add_assoc]
  have hSum : (q t * ((1 - q s) * m⁻¹ * pst)) • P + ((1 - q t) * m⁻¹ * pst) • P =
      ((1-q t*q s)*m⁻¹*pst) • P := by
    rw [← add_smul (q t * ((1-q s)*m⁻¹*pst)) ((1-q t)*m⁻¹*pst) P]
    congr 1
    ring
  rw [hSum]

end YauGap.Geometry
