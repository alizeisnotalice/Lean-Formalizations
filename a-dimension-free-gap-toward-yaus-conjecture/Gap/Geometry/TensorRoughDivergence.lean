module

public import Gap.Geometry.VectorRoughLaplacian

/-! # The rough Laplacian and tensor divergence commutator on the sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem divTensor_eqOn_round (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y = W y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor V x = divTensor W x := by
  unfold divTensor
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_eqOn_round_tangent hn hV hW he hx (proj_tangent hn hx _)]

theorem tensorCasimirField_contDiff {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (tensorCasimirField V) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  have hS : ContDiff ℝ ∞ (fun x =>
    ∑ i, ∑ j, tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      tensorLieDerivative_contDiff (K i j) (tensorLieDerivative_contDiff (K i j) hV)
  exact hS.const_smul _

private theorem divTensor_const_smul (a : ℝ) (V : Amb n → End n) (x : Amb n) :
    divTensor (a • V) x = a • divTensor V x := by
  simp only [divTensor_eq_post,fderiv_const_smul_field,Pi.smul_apply,map_smul]

private theorem divTensor_finsetSum {ι : Type*} (s : Finset ι) {V : ι → Amb n → End n}
    (hV : ∀ i ∈ s, ContDiff ℝ ∞ (V i)) (x : Amb n) :
    divTensor (fun y => ∑ i ∈ s, V i y) x = ∑ i ∈ s, divTensor (V i) x := by
  have he : (fun y => ∑ i ∈ s, V i y) = ∑ i ∈ s, V i := by
    funext y
    simp only [Finset.sum_apply]
  simp_rw [divTensor_eq_post]
  rw [he, fderiv_sum (fun i hi => (hV i hi).differentiable (by simp) x), map_sum]

theorem divTensor_tensorCasimirField {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    divTensor (tensorCasimirField V) x = vectorCasimirField (divTensor V) x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F := fun i j => tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V)
  have hs (i j) : ContDiff ℝ ∞ (F i j) :=
    tensorLieDerivative_contDiff _ (tensorLieDerivative_contDiff _ hV)
  change divTensor ((1/(2*(n : ℝ))) • (fun y => ∑ i, ∑ j, F i j y)) x = _
  have hOuter := divTensor_finsetSum (V := fun i y => ∑ j, F i j y) Finset.univ
    (fun i _ => ContDiff.sum (fun j _ => hs i j)) x
  rw [divTensor_const_smul, hOuter]
  have hInner (i : Fin (n+2)) :
      divTensor (fun y => ∑ j, F i j y) x = ∑ j, divTensor (F i j) x :=
    divTensor_finsetSum Finset.univ (fun j _ => hs i j) x
  simp_rw [hInner]
  have hD (i j) : divTensor (F i j) x =
      vectorLieDerivative (K i j) (vectorLieDerivative (K i j) (divTensor V)) x :=
    divTensor_lieDerivative_second (e i) (e j) hV x
  simp_rw [hD]
  rfl

/-- The first identity of (T13), including the exact curvature coefficients
for the actual sphere of radius √n. -/
theorem divTensor_roughLapTensor (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V y v⟫_ℝ = ⟪v,V y u⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (roughLapTensor V) x =
      roughLapVector (divTensor V) x + (((n : ℝ)+2)/(n : ℝ)) • divTensor V x -
      (2/(n : ℝ)) • gradS (roundTensorTrace V) x := by
  let p := roundTensorTrace V
  let a : ℝ := 2/(n : ℝ)
  let m : ℝ := (n : ℝ)+1
  let B := fun y => a • (p y • proj y) + (-(a*m)) • V y
  let T := fun y => roughLapTensor V y + B y
  have hp : ContDiff ℝ ∞ p := contDiff_roundTensorTrace hV
  have hM : ContDiff ℝ ∞ (fun y => p y • proj y) := hp.smul contDiff_proj
  have hB : ContDiff ℝ ∞ B := (hM.const_smul _).add (hV.const_smul _)
  have hR : ContDiff ℝ ∞ (roughLapTensor V) := roughLapTensor_contDiff hV
  have hT : ContDiff ℝ ∞ T := hR.add hB
  have he (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : tensorCasimirField V y = T y := by
    rw [tensorCasimirField_eq_rough hn hV hTan hy (hSym y hy)]
    change roughLapTensor V y + a • (p y • proj y - m • V y) =
      roughLapTensor V y + (a • (p y • proj y) + (-(a*m)) • V y)
    have hNeg : (-(a*m) : ℝ) • V y = -((a*m) • V y) := by
      ext1 v
      change (-(a*m) : ℝ) • V y v = -((a*m) • V y v)
      exact neg_smul (a*m) (V y v)
    rw [smul_sub,smul_smul a m (V y),sub_eq_add_neg,hNeg]
  have hEq := divTensor_eqOn_round hn (tensorCasimirField_contDiff hV) hT he hx
  rw [divTensor_tensorCasimirField hV,
    vectorCasimirField_eq_rough hn (contDiff_divTensor hV) (fun _ hy => divTensor_tangent hn V hy) hx] at hEq
  have hOuter : divTensor T x = divTensor (roughLapTensor V) x + divTensor B x := by
    have h := divTensor_add_smul hR hB 1 1 x
    simpa only [one_smul] using h
  have hInner : divTensor B x = a • gradS p x - (a*m) • divTensor V x := by
    have h := divTensor_add_smul hM hV a (-(a*m)) x
    simpa only [B, divTensor_scalar_metric hn hp hx, neg_smul, sub_eq_add_neg] using h
  rw [hOuter,hInner] at hEq
  change divTensor (roughLapTensor V) x = roughLapVector (divTensor V) x +
    (((n : ℝ)+2)/(n : ℝ)) • divTensor V x - a • gradS p x
  have hCoeff : a*m-1 = ((n : ℝ)+2)/(n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp only [a,m]
    field_simp
    ring
  calc
    _ = divTensor (roughLapTensor V) x + (a • gradS p x - (a*m) • divTensor V x) -
        (a • gradS p x - (a*m) • divTensor V x) := by abel
    _ = (roughLapVector (divTensor V) x - divTensor V x) -
        (a • gradS p x - (a*m) • divTensor V x) := by rw [← hEq]
    _ = roughLapVector (divTensor V) x + (a*m-1) • divTensor V x - a • gradS p x := by
      rw [sub_smul,one_smul]
      abel
    _ = _ := by rw [hCoeff]

end YauGap.Geometry
