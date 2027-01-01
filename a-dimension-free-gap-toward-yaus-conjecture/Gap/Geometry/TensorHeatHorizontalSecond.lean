module

public import Gap.Geometry.TensorHeatHorizontal

/-! # Second covariant derivatives from horizontal geodesic rotations -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable local instance : NormedAlgebra ℚ (End n) := .restrictScalars ℚ ℝ (End n)

private theorem coordinateRotation_commutes_own_plane (a b : Amb n) (t : ℝ) (w : Amb n) :
    planeKilling a b ((coordinateRotation a b t : End n) w) =
      (coordinateRotation a b t : End n) (planeKilling a b w) := by
  have h : Commute (planeKilling a b) (t • planeKilling a b) :=
    (Commute.refl (planeKilling a b)).smul_right t
  have h' := h.exp_right
  exact DFunLike.congr_fun h'.eq w

private theorem proj_apply_directional (x u w : Amb n) :
    fderiv ℝ (fun y => proj y u) x w =
      -(n : ℝ)⁻¹ • (⟪w,u⟫_ℝ • x + ⟪x,u⟫_ℝ • w) := by
  have he : (fun y : Amb n => ⟪y,u⟫_ℝ) = ⇑(innerSL ℝ u) :=
    funext fun y => real_inner_comm u y
  have hI : HasFDerivAt (fun y : Amb n => ⟪y,u⟫_ℝ) (innerSL ℝ u) x := by
    rw [he]
    exact (innerSL ℝ u).hasFDerivAt
  have h := (hasFDerivAt_const u x).sub
    ((hI.smul (hasFDerivAt_id x)).const_smul (n : ℝ)⁻¹)
  have hP : (fun y => proj y u) = fun y => u - (n : ℝ)⁻¹ • (⟪y,u⟫_ℝ • y) := by
    funext y
    simp only [proj_apply, smul_smul]
  rw [hP]
  change HasFDerivAt (fun y => u - (n : ℝ)⁻¹ • (⟪y,u⟫_ℝ • y)) _ x at h
  rw [h.fderiv, zero_sub]
  change -((n : ℝ)⁻¹ • (⟪x,u⟫_ℝ • w + ⟪u,w⟫_ℝ • x)) = _
  rw [real_inner_comm w u, add_comm (⟪x,u⟫_ℝ • w), ← neg_smul]

private theorem covDTensor_proj_argument (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (V : Amb n → End n) (u : Amb n) :
    covDTensor V x (proj x u) = covDTensor V x u := by
  unfold covDTensor
  rw [proj_idempotent hn hx]

/-- At a physical sphere point, a scaled rotation in the radial–tangent
plane gives the exact second derivative of a tangent tensor in the
geodesic direction, with the two tangent slots projected. -/
theorem tensorLieDerivative_horizontal_second (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hu : ⟪u,x⟫_ℝ = 0) :
    let K := (n : ℝ)⁻¹ • planeKilling x u
    tensorLieDerivative K (tensorLieDerivative K V) x =
      covDTensor (fun y => covDTensor V y u) x u := by
  let a := (n : ℝ)⁻¹ • x
  let K := planeKilling a u
  let g := fun t => coordinateRotation a u t
  let γ := fun t => (g t : End n) x
  have hKdef : K = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
  obtain ⟨hKx,hHor⟩ := planeKilling_horizontal hn hx hu
  have hKxu : K x = u := by rw [hKdef]; exact hKx
  have hHor' (z : Amb n) : proj x (K (proj x z)) = 0 := by
    rw [hKdef]
    exact DFunLike.congr_fun hHor z
  have hγS (t : ℝ) : ‖γ t‖ = Real.sqrt (n : ℝ) := (Unitary.norm_map (g t) x).trans hx
  have hHorOrbit (t : ℝ) (z : Amb n) : proj (γ t) (K (proj (γ t) z)) = 0 := by
    let G := Unitary.linearIsometryEquiv (g t)
    let w := G.symm z
    have h1 : proj (γ t) z = G (proj x w) := by
      rw [← G.apply_symm_apply z]
      exact proj_rotate (g t) x w
    have h2 : K (G (proj x w)) = G (K (proj x w)) :=
      coordinateRotation_commutes_own_plane a u t _
    have h3 : proj (γ t) (G (K (proj x w))) = G (proj x (K (proj x w))) :=
      proj_rotate (g t) x _
    rw [h1,h2,h3,hHor',map_zero]
  have hXU : proj x u = u := by
    rw [proj_apply, real_inner_comm u x, hu, zero_smul, smul_zero, sub_zero]
  have hKu : K u = -(n : ℝ)⁻¹ • (‖u‖ ^ 2 • x) := by
    rw [hKdef]
    change (n : ℝ)⁻¹ • planeKilling x u u = _
    rw [planeKilling_apply, real_inner_comm u x, hu, zero_smul, zero_sub, smul_neg,
      real_inner_self_eq_norm_sq, ← neg_smul]
  have hγ0 : γ 0 = x := by
    unfold γ g
    rw [coordinateRotation_zero]
    rfl
  have hγD : HasDerivAt γ u 0 :=
    hKxu ▸ coordinateRotation_curve_derivative_zero a u x
  have hKD : HasDerivAt (fun t => K (γ t)) (K u) 0 :=
    K.hasFDerivAt.comp_hasDerivAt 0 hγD
  have hPD : HasDerivAt (fun t => proj (γ t) u) (K u) 0 := by
    have hDiff : DifferentiableAt ℝ (fun y => proj y u) (γ 0) :=
      ((contDiff_proj.clm_apply (contDiff_const (c := u))).differentiable (by simp) _)
    have h := hDiff.hasFDerivAt.comp_hasDerivAt 0 hγD
    rw [hγ0, proj_apply_directional, real_inner_self_eq_norm_sq, real_inner_comm u x,
      hu, zero_smul, add_zero] at h
    rwa [hKu]
  let F := fun y => tensorLieDerivative K V y
  let B := fun y => covDTensor V y u
  let C := fun p : Amb n × Amb n => covDTensor V p.1 p.2
  let X := fun t => (γ t,K (γ t))
  let Y := fun t => (γ t,proj (γ t) u)
  have hXY : X 0 = Y 0 := by simp only [X,Y,hγ0,hXU,hKxu]
  have hXD : HasDerivAt X (u,K u) 0 := hγD.prodMk hKD
  have hYD : HasDerivAt Y (u,K u) 0 := hγD.prodMk hPD
  have hC : ContDiff ℝ ∞ C := covDTensor_contDiff_joint hV
  have hCX := (hC.differentiable (by simp) (X 0)).hasFDerivAt.comp_hasDerivAt 0 hXD
  have hCY := (hC.differentiable (by simp) (Y 0)).hasFDerivAt.comp_hasDerivAt 0 hYD
  have hFX : F ∘ γ = C ∘ X := by
    funext t
    exact tensorLieDerivative_of_horizontal_planar a u hV hTan (hγS t) (hHorOrbit t)
  have hBY : B ∘ γ = C ∘ Y := by
    funext t
    exact (covDTensor_proj_argument hn (hγS t) V u).symm
  rw [← hFX, hXY] at hCX
  rw [← hBY] at hCY
  have hF : ContDiff ℝ ∞ F := tensorLieDerivative_contDiff K hV
  have hB : ContDiff ℝ ∞ B := covDTensor_contDiff hV contDiff_const
  have hFD := (hF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγD
  have hBD := (hB.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγD
  have hD := (hFD.unique hCX).trans (hCY.unique hBD)
  rw [hγ0] at hD
  have hFT := tensorLieDerivative_tangent_planar a u hV hTan
  have hL := tensorLieDerivative_of_horizontal_planar a u hF hFT hx hHor'
  change tensorLieDerivative K F x = covDTensor F x (K x) at hL
  rw [hKxu] at hL
  have hCov : covDTensor F x u = covDTensor B x u := by
    unfold covDTensor
    rw [hXU,hD]
  rw [← hKdef]
  exact hL.trans hCov

end YauGap.Geometry
