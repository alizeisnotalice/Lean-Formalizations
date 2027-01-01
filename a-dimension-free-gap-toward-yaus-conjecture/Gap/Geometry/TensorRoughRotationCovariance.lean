module

public import Gap.Geometry.RoundRoughHeatPositive
public import Gap.Geometry.TensorGradientRotation

/-! # Rotation covariance from the genuine rough equation -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem contDiff_rotateTensor_fixed (g : TensorRotationGroup n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (rotateTensor g V) :=
  (rotationTensor_contDiff_param hV).comp (contDiff_id.prodMk contDiff_const)

theorem rotateTensor_tangent (g : TensorRotationGroup n)
    {V : Amb n → End n} (hTan : TangentRoundTensor V) :
    TangentRoundTensor (rotateTensor g V) := by
  let G := Unitary.linearIsometryEquiv g
  intro x hx
  have h := hTan (G x) ((Unitary.norm_map g x).trans hx)
  refine ⟨?_,?_⟩
  · change G.symm (V (G x) (G x)) = 0
    rw [h.1,map_zero]
  · intro u
    change ⟪G.symm (V (G x) (G u)),x⟫_ℝ = 0
    rw [← G.inner_map_map (G.symm _) x, G.apply_symm_apply]
    exact h.2 (G u)

theorem roundRoughHeat_symmetric (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : Continuous V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ) (u v : Amb n) :
    ⟪u,roundRoughHeat hn t V x v⟫_ℝ = ⟪v,roundRoughHeat hn t V x u⟫_ℝ := by
  let m := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let p := (1-q)*m⁻¹*scalarRotationHeat hn t (roundTensorTrace V) x
  change ⟪u,q • tensorRotationHeat hn t V x v + p • proj x v⟫_ℝ =
    ⟪v,q • tensorRotationHeat hn t V x u + p • proj x u⟫_ℝ
  have hp : ⟪u,proj x v⟫_ℝ = ⟪v,proj x u⟫_ℝ :=
    (proj_inner_swap x u v).symm.trans (real_inner_comm _ _)
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,tensorRotationHeat_symmetric hn t hV hx hSym u v,hp]

theorem roughLapTensor_rotateTensor (g : TensorRotationGroup n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    roughLapTensor (rotateTensor g V) x = rotateTensor g (roughLapTensor V) x := by
  let G := Unitary.linearIsometryEquiv g
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let b := e.map G
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L := (C (star g : End n)).comp (C.flip (g : End n))
  have h (i : Fin (n+2)) : (fun y => covDTensor (rotateTensor g V) y (e i)) =
      rotateTensor g (fun y => covDTensor V y (b i)) :=
    funext fun y => covDTensor_rotateTensor g hV y (e i)
  have hC (i : Fin (n+2)) : ContDiff ℝ ∞ (fun y => covDTensor V y (b i)) :=
    covDTensor_contDiff hV contDiff_const
  rw [roughLapTensor_eq_orthonormalBasis (contDiff_rotateTensor_fixed g hV) x e]
  simp_rw [h, covDTensor_rotateTensor g (hC _)]
  change ∑ i, L (covDTensor (fun y => covDTensor V y (b i)) (G x) (b i)) =
    L (roughLapTensor V (G x))
  rw [← map_sum,← roughLapTensor_eq_orthonormalBasis hV (G x) b]

private theorem form_zero_of_unit_tangent (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) {W : End n}
    (hRad : W x = 0) (hOut : ∀ v, ⟪W v,x⟫_ℝ = 0)
    (hSym : ∀ u v, ⟪u,W v⟫_ℝ = ⟪v,W u⟫_ℝ)
    (hZero : ∀ w, ‖w‖ = 1 → ⟪w,x⟫_ℝ = 0 → ⟪w,W w⟫_ℝ = 0) : W = 0 := by
  have hTang (u : Amb n) (hu : ⟪u,x⟫_ℝ = 0) : ⟪u,W u⟫_ℝ = 0 := by
    by_cases h : u = 0
    · simp [h]
    · let w := ‖u‖⁻¹ • u
      have hr : 0 < ‖u‖ := norm_pos_iff.mpr h
      have hw : ‖w‖ = 1 := by
        change ‖‖u‖⁻¹ • u‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
      have hwt : ⟪w,x⟫_ℝ = 0 := by
        change ⟪‖u‖⁻¹ • u,x⟫_ℝ = 0
        rw [real_inner_smul_left,hu,mul_zero]
      have hU : u = ‖u‖ • w := by
        change u = ‖u‖ • (‖u‖⁻¹ • u)
        rw [smul_inv_smul₀ hr.ne']
      conv => lhs; rw [hU]
      rw [map_smul,real_inner_smul_left,real_inner_smul_right,hZero w hw hwt,mul_zero,mul_zero]
  have hIn : W.comp (proj x) = W := comp_proj_of_annihilates hRad
  have hDiag (u : Amb n) : ⟪u,W u⟫_ℝ = 0 := by
    have h := hTang (proj x u) (proj_tangent hn hx u)
    rw [proj_inner_swap] at h
    have hP : proj x (W (proj x u)) = W u := by
      change proj x ((W.comp (proj x)) u) = W u
      rw [hIn,proj_apply,real_inner_comm (W u) x,hOut,zero_smul,smul_zero,sub_zero]
    rwa [hP] at h
  ext1 v
  apply ext_inner_left ℝ
  intro u
  have h := hDiag (u+v)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,hDiag,hDiag,hSym u v] at h
  rw [show (0 : End n) v = 0 from rfl, inner_zero_right]
  rw [hSym]
  linarith

/-- Two tensor solutions of the rough equation with common initial data agree
on the sphere, by applying the actual minimum principle to their difference
with each sign. -/
theorem eq_of_solves_rough_heat (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {U V : ℝ → Amb n → End n}
    (hU : ContinuousOn (Function.uncurry U) (Ici (0:ℝ) ×ˢ univ))
    (hV : ContinuousOn (Function.uncurry V) (Ici (0:ℝ) ×ˢ univ))
    (hUs : ∀ r ≥ 0, ContDiff ℝ ∞ (U r))
    (hVs : ∀ r ≥ 0, ContDiff ℝ ∞ (V r))
    (hUt : ∀ r ≥ 0, TangentRoundTensor (U r))
    (hVt : ∀ r ≥ 0, TangentRoundTensor (V r))
    (hUp : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ w,
      HasDerivAt (fun a => ⟪w,U a y w⟫_ℝ) ⟪w,roughLapTensor (U r) y w⟫_ℝ r)
    (hVp : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ w,
      HasDerivAt (fun a => ⟪w,V a y w⟫_ℝ) ⟪w,roughLapTensor (V r) y w⟫_ℝ r)
    (hUσ : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,U t y b⟫_ℝ = ⟪b,U t y a⟫_ℝ)
    (hVσ : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V t y b⟫_ℝ = ⟪b,V t y a⟫_ℝ)
    (hInit : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → U 0 y = V 0 y) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) : U t x = V t x := by
  have hUnit {A B : ℝ → Amb n → End n}
      (hA : ContinuousOn (Function.uncurry A) (Ici (0:ℝ) ×ˢ univ))
      (hB : ContinuousOn (Function.uncurry B) (Ici (0:ℝ) ×ˢ univ))
      (hAs : ∀ r ≥ 0, ContDiff ℝ ∞ (A r)) (hBs : ∀ r ≥ 0, ContDiff ℝ ∞ (B r))
      (hAt : ∀ r ≥ 0, TangentRoundTensor (A r)) (hBt : ∀ r ≥ 0, TangentRoundTensor (B r))
      (hAp : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ w,
        HasDerivAt (fun a => ⟪w,A a y w⟫_ℝ) ⟪w,roughLapTensor (A r) y w⟫_ℝ r)
      (hBp : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ w,
        HasDerivAt (fun a => ⟪w,B a y w⟫_ℝ) ⟪w,roughLapTensor (B r) y w⟫_ℝ r)
      (h0 : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → A 0 y = B 0 y)
      (w : Amb n) (hw : ‖w‖ = 1) (hwt : ⟪w,x⟫_ℝ = 0) :
      ⟪w,B t x w⟫_ℝ ≤ ⟪w,A t x w⟫_ℝ := by
    let D := fun r y => A r y - B r y
    have hDs (r) (hr : 0 ≤ r) : ContDiff ℝ ∞ (D r) := (hAs r hr).sub (hBs r hr)
    have hDt (r) (hr : 0 ≤ r) : TangentRoundTensor (D r) := by
      intro y hy
      have ha := hAt r hr y hy
      have hb := hBt r hr y hy
      refine ⟨?_,?_⟩
      · change A r y y - B r y y = 0
        rw [ha.1,hb.1,sub_self]
      · intro v
        change ⟪A r y v-B r y v,y⟫_ℝ = 0
        rw [inner_sub_left,ha.2,hb.2,sub_self]
    have hDp (r) (hr : 0 < r) (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (v) :
        HasDerivAt (fun a => ⟪v,D a y v⟫_ℝ) ⟪v,roughLapTensor (D r) y v⟫_ℝ r := by
      have hLin : roughLapTensor (D r) y = roughLapTensor (A r) y - roughLapTensor (B r) y := by
        have h := roughLapTensor_add_smul (hAs r hr.le) (hBs r hr.le) 1 (-1) y
        have hNeg (T : End n) : (-1 : ℝ) • T = -T := by
          ext1 u
          change (-1 : ℝ) • T u = -T u
          exact neg_one_smul ℝ _
        simpa only [one_smul,hNeg,sub_eq_add_neg,D] using h
      rw [hLin]
      have h := (hAp r hr y hy v).sub (hBp r hr y hy v)
      have hFun : (fun a => ⟪v,D a y v⟫_ℝ) = fun a => ⟪v,A a y v⟫_ℝ - ⟪v,B a y v⟫_ℝ := by
        funext a
        change ⟪v,A a y v-B a y v⟫_ℝ = _
        rw [inner_sub_right]
      rw [hFun]
      have hVal : ⟪v,(roughLapTensor (A r) y - roughLapTensor (B r) y) v⟫_ℝ =
          ⟪v,roughLapTensor (A r) y v⟫_ℝ - ⟪v,roughLapTensor (B r) y v⟫_ℝ := by
        change ⟪v,roughLapTensor (A r) y v-roughLapTensor (B r) y v⟫_ℝ = _
        rw [inner_sub_right]
      rw [hVal]
      exact h
    have hD0 (y) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (v : Amb n) (_ : ⟪v,y⟫_ℝ = 0) :
        0 ≤ ⟪v,D 0 y v⟫_ℝ := by
      change 0 ≤ ⟪v,A 0 y v-B 0 y v⟫_ℝ
      rw [h0 y hy,sub_self,inner_zero_right]
    have h := positive_unit_of_solves_rough_heat hn ht (U := D) (hA.sub hB) hDs hDt hDp hD0 hx hw hwt
    change 0 ≤ ⟪w,A t x w-B t x w⟫_ℝ at h
    rwa [inner_sub_right,sub_nonneg] at h
  have hRadU := hUt t ht x hx
  have hRadV := hVt t ht x hx
  apply sub_eq_zero.mp
  apply form_zero_of_unit_tangent hn hx
  · change U t x x - V t x x = 0
    rw [hRadU.1,hRadV.1,sub_self]
  · intro w
    change ⟪U t x w-V t x w,x⟫_ℝ = 0
    rw [inner_sub_left,hRadU.2,hRadV.2,sub_self]
  · intro a b
    change ⟪a,U t x b - V t x b⟫_ℝ = ⟪b,U t x a - V t x a⟫_ℝ
    rw [inner_sub_right,inner_sub_right,hUσ x hx,hVσ x hx]
  · intro w hw hwt
    change ⟪w,U t x w-V t x w⟫_ℝ = 0
    rw [inner_sub_right,sub_eq_zero]
    exact le_antisymm
      (hUnit hV hU hVs hUs hVt hUt hVp hUp (fun y hy => (hInit y hy).symm) w hw hwt)
      (hUnit hU hV hUs hVs hUt hVt hUp hVp hInit w hw hwt)

/-- The genuine rough semigroup commutes with all ambient orthogonal
rotations of the physical sphere. -/
theorem roundRoughHeat_rotateTensor (hn : 0 < n) (g : TensorRotationGroup n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roundRoughHeat hn t (rotateTensor g V) x = rotateTensor g (roundRoughHeat hn t V) x := by
  let G := Unitary.linearIsometryEquiv g
  let L := fun r => roundRoughHeat hn (Real.toNNReal r) (rotateTensor g V)
  let U := fun r => roundRoughHeat hn (Real.toNNReal r) V
  let R := fun r => rotateTensor g (U r)
  have hRσ (r : ℝ) (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
      ⟪a,R r y b⟫_ℝ = ⟪b,R r y a⟫_ℝ := by
    change ⟪a,rotateTensor g (U r) y b⟫_ℝ = ⟪b,rotateTensor g (U r) y a⟫_ℝ
    rw [rotateTensor_pair,rotateTensor_pair]
    exact roundRoughHeat_symmetric hn _ hV.continuous ((Unitary.norm_map g y).trans hy) hSym _ _
  have hVσ (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (a b : Amb n) :
      ⟪a,rotateTensor g V y b⟫_ℝ = ⟪b,rotateTensor g V y a⟫_ℝ := by
    rw [rotateTensor_pair,rotateTensor_pair]
    exact hSym _ ((Unitary.norm_map g y).trans hy) _ _
  have hLV : ContDiff ℝ ∞ (rotateTensor g V) := contDiff_rotateTensor_fixed g hV
  have hLT : TangentRoundTensor (rotateTensor g V) := rotateTensor_tangent g hTan
  have hRc : Continuous (Function.uncurry R) := by
    let j : ℝ × Amb n → ℝ × Amb n := fun z => (z.1,G z.2)
    let M := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
    let B : End n →L[ℝ] End n := (M (star g : End n)).comp (M.flip (g : End n))
    have hj : Continuous j := continuous_fst.prodMk (G.continuous.comp continuous_snd)
    have hU := roundRoughHeat_joint_continuous hn hV
    exact B.continuous.comp (hU.comp hj)
  have hU_s (r : ℝ) : ContDiff ℝ ∞ (U r) := roundRoughHeat_contDiff hn _ hV
  have hRp (r : ℝ) (hr : 0 < r) (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) (w : Amb n) :
      HasDerivAt (fun a => ⟪w,R a y w⟫_ℝ) ⟪w,roughLapTensor (R r) y w⟫_ℝ r := by
    have h := roundRoughHeat_derivative hn hV hTan hSym ((Unitary.norm_map g y).trans hy)
      (G w) (G w) hr
    have he : (fun a => ⟪w,R a y w⟫_ℝ) = fun a => ⟪G w,U a (G y) (G w)⟫_ℝ :=
      funext fun a => rotateTensor_pair g (U a) y w w
    rw [he]
    change HasDerivAt _ ⟪w,roughLapTensor (rotateTensor g (U r)) y w⟫_ℝ r
    rw [roughLapTensor_rotateTensor g (hU_s r),rotateTensor_pair]
    exact h
  have hInit (y : Amb n) (_ : ‖y‖ = Real.sqrt (n : ℝ)) : L 0 y = R 0 y := by
    simp only [L,R,U,Real.toNNReal_zero,roundRoughHeat_zero]
  have hEq := eq_of_solves_rough_heat hn (NNReal.coe_nonneg t) (U := L) (V := R)
    (roundRoughHeat_joint_continuous hn hLV).continuousOn hRc.continuousOn
    (fun r _ => roundRoughHeat_contDiff hn _ hLV)
    (fun r _ => contDiff_rotateTensor_fixed g (hU_s r))
    (fun r _ => roundRoughHeat_tangent hn _ hLV hLT hVσ)
    (fun r _ => rotateTensor_tangent g (roundRoughHeat_tangent hn _ hV hTan hSym))
    (fun r hr y hy w => roundRoughHeat_derivative hn hLV hLT hVσ hy w w hr) hRp
    (fun y hy a b => roundRoughHeat_symmetric hn _ hLV.continuous hy hVσ a b)
    (hRσ (t : ℝ)) hInit hx
  simpa only [L,R,U,Real.toNNReal_coe] using hEq

end YauGap.Geometry
