module

public import Gap.Geometry.TensorHeatJointContinuity
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Minimum principle for the intrinsic symmetric-tensor heat equation -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem deriv_deriv_nonneg_at_localMin {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (h : IsLocalMin f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have hE : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h,hM] with y hle hge using le_antisymm hge hle
  have h0 := hE.deriv.deriv_eq
  rw [show (deriv (fun _ : ℝ => f x)) = (fun _ => 0) from funext fun y => deriv_const y (f x),
    deriv_const] at h0
  exact hn.ne h0

/-- The unit tangent bundle as a closed subset of two Euclidean spheres. -/
def roundUnitTangentBundle (n : ℕ) : Set (Amb n × Amb n) :=
  {p | ‖p.1‖ = Real.sqrt (n : ℝ) ∧ ‖p.2‖ = 1 ∧ ⟪p.2,p.1⟫_ℝ = 0}

theorem isCompact_roundUnitTangentBundle (n : ℕ) : IsCompact (roundUnitTangentBundle n) := by
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ)) ×ˢ sphere (0 : Amb n) 1
  let C : Set (Amb n × Amb n) := {p | ⟪p.2,p.1⟫_ℝ = 0}
  have hS : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hC : IsClosed C := isClosed_eq (continuous_snd.inner continuous_fst) continuous_const
  have he : roundUnitTangentBundle n = S ∩ C := by
    ext p
    simp only [roundUnitTangentBundle, S,C, mem_ofPred_eq,mem_inter_iff, mem_prod,mem_sphere,dist_zero_right,
      and_assoc]
  rw [he]
  exact hS.inter_right hC

/-- At a minimum of a tensor's quadratic form over the unit tangent bundle
the rough Laplacian is nonnegative in the minimizing direction. -/
theorem roughLapTensor_nonneg_at_bundle_min (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x v : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hv : ‖v‖ = 1) (hvt : ⟪v,x⟫_ℝ = 0)
    (hmin : ∀ p ∈ roundUnitTangentBundle n, ⟪v,V x v⟫_ℝ ≤ ⟪p.2,V p.1 p.2⟫_ℝ) :
    0 ≤ ⟪v,roughLapTensor V x v⟫_ℝ := by
  have hDim : Module.finrank ℝ (roundTangent x) = n+1 := by
    have : Fact (Module.finrank ℝ (Amb n) = (n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    exact (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)).ne'
      (hx.symm.trans (by simp [h]))
  let b := (stdOrthonormalBasis ℝ (roundTangent x)).reindex (finCongr hDim)
  rw [roughLapTensor_eq_frame hn hV hx b]
  let L := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  change 0 ≤ L (∑ i, covDTensor (fun y => covDTensor V y (b i : Amb n)) x (b i : Amb n))
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  let a := (n : ℝ)⁻¹ • x
  let u : Amb n := b i
  let g := fun s => coordinateRotation a u s
  let q := fun s : ℝ => ⟪v,rotateTensor (g s) V x v⟫_ℝ
  have hu : ⟪u,x⟫_ℝ = 0 :=
    (real_inner_comm x u).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have hq0 : q 0 = ⟪v,V x v⟫_ℝ := by
    change ⟪v,rotateTensor (coordinateRotation a u 0) V x v⟫_ℝ = _
    rw [coordinateRotation_zero]
    simp [rotateTensor]
  have hq : IsLocalMin q 0 := by
    refine (show IsMinOn q univ 0 from ?_).isLocalMin univ_mem
    intro s _
    rw [hq0]
    change ⟪v,V x v⟫_ℝ ≤ ⟪v,rotateTensor (g s) V x v⟫_ℝ
    rw [rotateTensor_pair]
    apply hmin ((g s : End n) x,(g s : End n) v)
    change ‖(g s : End n) x‖ = Real.sqrt (n : ℝ) ∧ ‖(g s : End n) v‖ = 1 ∧
      ⟪(g s : End n) v,(g s : End n) x⟫_ℝ = 0
    let G := Unitary.linearIsometryEquiv (g s)
    exact ⟨(Unitary.norm_map _ _).trans hx,(Unitary.norm_map _ _).trans hv,
      (G.inner_map_map v x).trans hvt⟩
  have hqc : ContinuousAt q 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_tensor_derivative a u x hV 0)
    exact h.continuousAt
  have hD := deriv_deriv_nonneg_at_localMin hqc hq
  have hL := coordinateRotation_tensorProbe_deriv2 a u x v v hV
  change deriv (deriv q) 0 = _ at hL
  rw [hL,planeKilling_smul_first, tensorLieDerivative_horizontal_second hn hV hTan hx hu] at hD
  exact hD

private theorem lapS_one (n : ℕ) : lapS (fun _ : Amb n => (1 : ℝ)) = 0 := by
  funext x
  have h0 : gradient (fun _ : Amb n => (1 : ℝ)) = 0 := by
    funext y
    simpa only [map_zero,Pi.zero_apply] using (hasFDerivAt_const (1 : ℝ) y).hasGradientAt.gradient
  have h1 : gradS (fun _ : Amb n => (1 : ℝ)) = 0 := by
    funext y
    change proj y (gradient (fun _ : Amb n => (1 : ℝ)) y) = 0
    rw [h0,Pi.zero_apply,map_zero]
  rw [lapS,h1,divS,covD,show fderiv ℝ (0 : Amb n → Amb n) x = 0 by simp,
    ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,ContinuousLinearMap.toLinearMap_zero,map_zero]
  rfl

theorem roughLapTensor_proj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roughLapTensor proj x = 0 := by
  have h := roughLapTensor_scalar_metric hn (contDiff_const (c := (1 : ℝ))) hx
  simp only [one_smul,lapS_one,Pi.zero_apply] at h
  exact h.trans (zero_smul ℝ (proj x))

end YauGap.Geometry
