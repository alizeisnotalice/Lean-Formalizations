module

public import Gap.Geometry.TensorLieDivergence
public import Gap.Geometry.VectorStabilizer

/-! # The infinitesimal rotation generator on the spherical tangent bundle -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem vectorLieDerivative_tangent (a b : Amb n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ⟪Y y,y⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ⟪vectorLieDerivative (planeKilling a b) Y x,x⟫_ℝ = 0 := by
  let G := fun t => Unitary.linearIsometryEquiv (coordinateRotation a b t)
  let L := innerSL ℝ x
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_vector_derivative_zero a b x hY)
  have he : (fun t => L (rotateVector (coordinateRotation a b t) Y x)) = fun _ => (0 : ℝ) := by
    funext t
    change ⟪x,(G t).symm (Y (G t x))⟫_ℝ = 0
    rw [← (G t).inner_map_map x ((G t).symm (Y (G t x))), (G t).apply_symm_apply]
    exact (real_inner_comm (Y (G t x)) (G t x)).trans
      (hTan _ (((G t).isometry.norm_map_of_map_zero (map_zero (G t))) x |>.trans hx))
  change HasDerivAt (fun t => L (rotateVector (coordinateRotation a b t) Y x))
    (L (vectorLieDerivative (planeKilling a b) Y x)) 0 at hd
  rw [he] at hd
  exact (real_inner_comm x (vectorLieDerivative (planeKilling a b) Y x)).trans
    (hd.unique (hasDerivAt_const 0 0))

private theorem vectorLieDerivative_of_horizontal (a b : Amb n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ⟪Y y,y⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hKhor : ∀ u, proj x (planeKilling a b (proj x u)) = 0) :
    vectorLieDerivative (planeKilling a b) Y x = covD Y x (planeKilling a b x) := by
  let K := planeKilling a b
  have proj_of_tan (u : Amb n) (hu : ⟪u,x⟫_ℝ = 0) : proj x u = u := by
    have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm x u).symm.trans hu
    rw [proj_apply,hu',zero_smul,smul_zero,sub_zero]
  have hL := proj_of_tan _ (vectorLieDerivative_tangent a b hY hTan hx)
  have hK := proj_of_tan _ (planeKilling_tangent a b x)
  have hYx := proj_of_tan _ (hTan x hx)
  have hKY : proj x (K (Y x)) = 0 := hYx ▸ hKhor (Y x)
  change vectorLieDerivative K Y x = proj x (fderiv ℝ Y x (proj x (K x)))
  rw [← hL, hK]
  change proj x (fderiv ℝ Y x (K x) - K (Y x)) = _
  rw [map_sub, hKY, sub_zero]

private theorem covD_tangentRoundTensor (hn : 0 < n) (Y : Amb n → Amb n) :
    TangentRoundTensor (covD Y) := by
  intro y hy
  refine ⟨?_, fun v => proj_tangent hn hy (fderiv ℝ Y y (proj y v))⟩
  change proj y (fderiv ℝ Y y (proj y y)) = 0
  rw [proj_position_zero hn hy, map_zero,map_zero]

private theorem vectorLieDerivative_horizontal_second (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ⟪Y y,y⟫_ℝ = 0)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hu : ⟪u,x⟫_ℝ = 0) :
    let K := (n : ℝ)⁻¹ • planeKilling x u
    vectorLieDerivative K (vectorLieDerivative K Y) x = covDTensor (covD Y) x u u := by
  let a := (n : ℝ)⁻¹ • x
  let K := planeKilling a u
  have hK : K = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
  have hKxu : K x = u := hK ▸ (planeKilling_horizontal hn hx hu).1
  have hKhor (v : Amb n) : proj x (K (proj x v)) = 0 := by
    rw [hK]
    exact DFunLike.congr_fun (planeKilling_horizontal hn hx hu).2 v
  change vectorLieDerivative ((n : ℝ)⁻¹ • planeKilling x u)
    (vectorLieDerivative ((n : ℝ)⁻¹ • planeKilling x u) Y) x = _
  rw [← hK,vectorLieDerivative_of_horizontal a u (vectorLieDerivative_contDiff K hY)
    (fun _ hy => vectorLieDerivative_tangent a u hY hTan hy) hx hKhor,
    covD_vectorLieDerivative a u hY,
    tensorLieDerivative_of_horizontal_planar a u (contDiff_covD hY) (covD_tangentRoundTensor hn Y) hx hKhor]
  change covDTensor (covD Y) x (K x) (K x) = _
  rw [hKxu]

private theorem vectorLieDerivative_smul_generator (a : ℝ) (K : End n) (Y : Amb n → Amb n) (x : Amb n) :
    vectorLieDerivative (a • K) Y x = a • vectorLieDerivative K Y x := by
  change fderiv ℝ Y x (a • K x) - a • K (Y x) = a • (fderiv ℝ Y x (K x) - K (Y x))
  rw [map_smul, smul_sub]

private theorem vectorLieDerivative_smul_field (a : ℝ) (K : End n) (Y : Amb n → Amb n) (x : Amb n) :
    vectorLieDerivative K (a • Y) x = a • vectorLieDerivative K Y x := by
  unfold vectorLieDerivative
  rw [fderiv_const_smul_field]
  change a • fderiv ℝ Y x (K x) - K (a • Y x) = a • (fderiv ℝ Y x (K x) - K (Y x))
  rw [map_smul, smul_sub]

private theorem vectorLieDerivative_smul_second (a : ℝ) (K : End n) (Y : Amb n → Amb n) (x : Amb n) :
    vectorLieDerivative (a • K) (vectorLieDerivative (a • K) Y) x =
      a^2 • vectorLieDerivative K (vectorLieDerivative K Y) x := by
  rw [vectorLieDerivative_smul_generator, funext (vectorLieDerivative_smul_generator a K Y)]
  change a • vectorLieDerivative K (a • vectorLieDerivative K Y) x = _
  rw [vectorLieDerivative_smul_field, smul_smul, pow_two]

private theorem vectorLieDerivative_stabilizer {K : End n} (Y : Amb n → Amb n) {x : Amb n}
    (hK : K x = 0) : vectorLieDerivative K (vectorLieDerivative K Y) x = K (K (Y x)) := by
  simp only [vectorLieDerivative,hK,map_zero,zero_sub,map_neg,neg_neg]

private abbrev smoothVectorFields (n : ℕ) : Submodule ℝ (Amb n → Amb n) where
  carrier := {Y | ContDiff ℝ ∞ Y}
  add_mem' := by
    intro Y Z hY hZ
    change ContDiff ℝ ∞ Y at hY
    change ContDiff ℝ ∞ Z at hZ
    change ContDiff ℝ ∞ (fun x => Y x + Z x)
    exact hY.add hZ
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0 : Amb n))
    exact contDiff_const
  smul_mem' := by
    intro a Y hY
    change ContDiff ℝ ∞ Y at hY
    change ContDiff ℝ ∞ (fun x => a • Y x)
    exact hY.const_smul a

private theorem mem_smoothVectorFields (Y : Amb n → Amb n) :
    Y ∈ smoothVectorFields n ↔ ContDiff ℝ ∞ Y := by rfl

private def vectorLieAction (K : End n) : Module.End ℝ (smoothVectorFields n) where
  toFun Y := ⟨vectorLieDerivative K Y, (mem_smoothVectorFields _).2
    (vectorLieDerivative_contDiff K ((mem_smoothVectorFields _).1 Y.property))⟩
  map_add' := by
    intro Y Z
    apply Subtype.ext
    funext x
    have hY : ContDiff ℝ ∞ (Y : Amb n → Amb n) := (mem_smoothVectorFields _).1 Y.property
    have hZ : ContDiff ℝ ∞ (Z : Amb n → Amb n) := (mem_smoothVectorFields _).1 Z.property
    change vectorLieDerivative K (↑Y + ↑Z) x = vectorLieDerivative K Y x + vectorLieDerivative K Z x
    rw [vectorLieDerivative, fderiv_add (hY.differentiable (by simp) x) (hZ.differentiable (by simp) x)]
    change fderiv ℝ (↑Y : Amb n → Amb n) x (K x) + fderiv ℝ (↑Z : Amb n → Amb n) x (K x) -
      K (Y.val x + Z.val x) = _
    rw [map_add]
    unfold vectorLieDerivative
    abel
  map_smul' := by
    intro a Y
    apply Subtype.ext
    exact funext (vectorLieDerivative_smul_field a K Y)

private def vectorLieActionLinear : End n →ₗ[ℝ] Module.End ℝ (smoothVectorFields n) where
  toFun := vectorLieAction
  map_add' := by
    intro K L
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    funext x
    change fderiv ℝ (↑Y : Amb n → Amb n) x (K x + L x) - (K (Y.val x) + L (Y.val x)) =
      vectorLieDerivative K Y x + vectorLieDerivative L Y x
    rw [map_add]
    unfold vectorLieDerivative
    abel
  map_smul' := by
    intro a K
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    exact funext (vectorLieDerivative_smul_generator a K Y)

private theorem vectorLie_generator_basis_eq (b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    (∑ i, ∑ j, vectorLieDerivative (planeKilling (b i) (b j))
      (vectorLieDerivative (planeKilling (b i) (b j)) Y) x) =
      (∑ i, ∑ j, vectorLieDerivative (planeKilling (c i) (c j))
      (vectorLieDerivative (planeKilling (c i) (c j)) Y) x) := by
  let y : smoothVectorFields n := ⟨Y,(mem_smoothVectorFields _).2 hY⟩
  let W := Module.End ℝ (smoothVectorFields n)
  let ev : W →ₗ[ℝ] Amb n :=
    { toFun := fun A => (A y).val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let J : W →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ
    (fun f g => f.comp g)
    (by intro f g h; exact LinearMap.add_comp _ _ _)
    (by intro a f g; exact LinearMap.smul_comp _ _ _)
    (by intro f g h; exact LinearMap.comp_add _ _ _)
    (by intro a f g; exact LinearMap.comp_smul _ _ _)
  have h := congrArg ev (plane_generator_bilinear_basis_eq (vectorLieActionLinear (n := n)) J b c)
  simp only [map_sum] at h
  have hEv (K : End n) : ev (J (vectorLieActionLinear K) (vectorLieActionLinear K)) =
      vectorLieDerivative K (vectorLieDerivative K Y) x := rfl
  simpa only [hEv] using h

/-- The rough vector Laplacian, tracing the derivative of the covariant
differential. The ambient radial slot drops out by projection. -/
def roughLapVector (Y : Amb n → Amb n) (x : Amb n) : Amb n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, covDTensor (covD Y) x (e i) (e i)

/-- The ambient coordinate Casimir for the metric-dual one-form action. -/
def vectorCasimirField (Y : Amb n → Amb n) (x : Amb n) : Amb n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  (1/(2*(n : ℝ))) • (∑ i, ∑ j, vectorLieDerivative (K i j) (vectorLieDerivative (K i j) Y) x)

set_option maxHeartbeats 450000 in
theorem vectorCasimirField_eq_rough (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ⟪Y y,y⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    vectorCasimirField Y x = roughLapVector Y x - Y x := by
  have hDim : Module.finrank ℝ (roundTangent x) = n+1 := by
    have : Fact (Module.finrank ℝ (Amb n) = (n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    have hNonzero := (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)).ne'
    exact hNonzero (hx.symm.trans (by simp [h]))
  let b := (stdOrthonormalBasis ℝ (roundTangent x)).reindex (finCongr hDim)
  let r := Real.sqrt (n : ℝ)
  let z := r⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  have hc (i : Fin (n+1)) : ⟪(b i : Amb n),x⟫_ℝ = 0 :=
    (real_inner_comm x (b i : Amb n)).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have he : Orthonormal ℝ e := by
    change Orthonormal ℝ (Matrix.vecCons z (fun i : Fin (n+1) => (b i : Amb n)))
    refine orthonormal_vecCons_iff.mpr ⟨norm_round_radial_unit hn hx,?_, b.orthonormal⟩
    intro i
    change ⟪r⁻¹ • x,(b i : Amb n)⟫_ℝ = 0
    have hi : ⟪x,(b i : Amb n)⟫_ℝ = 0 := (real_inner_comm x (b i : Amb n)).symm.trans (hc i)
    rw [real_inner_smul_left,hi,mul_zero]
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB (i : Fin (n+2)) : B i = e i :=
    congrFun (OrthonormalBasis.coe_mk he hSpan.ge) i
  let C : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n :=
    LinearMap.mk₂ ℝ (fun u v => covDTensor (covD Y) x u v)
      (by intro u v w; rw [covDTensor_add_slot]; rfl)
      (by intro c u v; rw [covDTensor_smul_slot]; rfl)
      (by intro u v w; rw [map_add])
      (by intro c u v; rw [map_smul])
  let J := ∑ i : Fin (n+1), C (b i) (b i)
  have hJ : roughLapVector Y x = J := by
    have h := sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) B C
    simp only [hB] at h
    rw [Fin.sum_univ_succ (f := fun i => C (e i) (e i))] at h
    change roughLapVector Y x = C z z + J at h
    have hz : proj x z = 0 := by
      change proj x (r⁻¹ • x) = 0
      rw [map_smul,proj_position_zero hn hx,smul_zero]
    have hz0 : C z z = 0 := by
      change proj x (fderiv ℝ (covD Y) x (proj x z) (proj x z)) = 0
      simp only [hz,map_zero]
    rwa [hz0,zero_add] at h
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => vectorLieDerivative (K i j) (vectorLieDerivative (K i j) Y) x
  have h0 : H 0 0 = 0 := by
    have hK : K 0 0 = 0 := by
      ext1 v
      change planeKilling z z v = 0
      rw [planeKilling_apply,sub_self]
    change vectorLieDerivative (K 0 0) (vectorLieDerivative (K 0 0) Y) x = 0
    rw [hK]
    simp [vectorLieDerivative]
  have hr : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : r * (n : ℝ)⁻¹ = r⁻¹ := by
    rw [← hr]
    field_simp
  have h01 (i : Fin (n+1)) : H 0 i.succ = (n : ℝ) • C (b i) (b i) := by
    let A := (n : ℝ)⁻¹ • planeKilling x (b i : Amb n)
    have hK : K 0 i.succ = r • A := by
      change planeKilling (r⁻¹ • x) (b i : Amb n) = r • A
      rw [planeKilling_smul_first, show A = (n : ℝ)⁻¹ • planeKilling x (b i : Amb n) from rfl,
        smul_smul,hR]
    have hL := vectorLieDerivative_horizontal_second hn hY hTan hx (hc i)
    change vectorLieDerivative A (vectorLieDerivative A Y) x = C (b i) (b i) at hL
    change vectorLieDerivative (K 0 i.succ) (vectorLieDerivative (K 0 i.succ) Y) x = _
    rw [hK,vectorLieDerivative_smul_second,hL,hr]
  have h10 (i : Fin (n+1)) : H i.succ 0 = (n : ℝ) • C (b i) (b i) := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      change planeKilling (b i : Amb n) z = (-1 : ℝ) • planeKilling z (b i : Amb n)
      rw [planeKilling_swap (b i : Amb n) z, neg_one_smul]
    change vectorLieDerivative (K i.succ 0) (vectorLieDerivative (K i.succ 0) Y) x = _
    rw [hK,vectorLieDerivative_smul_second, show (-1 : ℝ)^2 = 1 by norm_num,one_smul]
    exact h01 i
  have hStab : (∑ i : Fin (n+1), ∑ j : Fin (n+1), H i.succ j.succ) = (-2*(n : ℝ)) • Y x := by
    have hz (i j : Fin (n+1)) : K i.succ j.succ x = 0 := by
      change planeKilling (b i : Amb n) (b j : Amb n) x = 0
      rw [planeKilling_apply,hc,hc,zero_smul,zero_smul,sub_self]
    have he' (i j : Fin (n+1)) : H i.succ j.succ = ((K i.succ j.succ)*(K i.succ j.succ)) (Y x) :=
      vectorLieDerivative_stabilizer Y (hz i j)
    simp_rw [he']
    let L := ContinuousLinearMap.apply ℝ (Amb n) (Y x)
    change ∑ i : Fin (n+1), ∑ j : Fin (n+1), L ((K i.succ j.succ)*(K i.succ j.succ)) = _
    have he'' := congrArg L (sum_planeKilling_square_round hn hx b)
    simp only [map_sum,map_smul] at he''
    have hP : L (proj x) = Y x := by
      change proj x (Y x) = _
      have hy : ⟪x,Y x⟫_ℝ = 0 := (real_inner_comm x (Y x)).symm.trans (hTan x hx)
      rw [proj_apply,hy,zero_smul,smul_zero,sub_zero]
    rw [hP] at he''
    exact he'' 
  have hSum : (∑ i, ∑ j, H i j) = (n : ℝ) • J + ((n : ℝ) • J + (-2*(n : ℝ)) • Y x) := by
    rw [Fin.sum_univ_succ (f := fun i => ∑ j, H i j), Fin.sum_univ_succ (f := H 0),h0,zero_add]
    have hRows (i : Fin (n+1)) :
        (∑ j : Fin (n+2), H i.succ j) = H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
      Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
    simp_rw [hRows,h01,h10,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [hStab]
  unfold vectorCasimirField
  dsimp only
  rw [vectorLie_generator_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) B hY x]
  simp only [hB]
  change (1/(2*(n : ℝ))) • (∑ i, ∑ j, H i j) = _
  have hN1 : (1/(2*(n : ℝ)))*(n : ℝ) + (1/(2*(n : ℝ)))*(n : ℝ) = 1 := by
    field_simp
    norm_num
  have hN2 : (1/(2*(n : ℝ)))*(-2*(n : ℝ)) = -1 := by field_simp
  rw [hSum,hJ]
  simp only [smul_add,smul_smul]
  rw [← add_assoc]
  rw [← add_smul ((1/(2*(n : ℝ)))*(n : ℝ)) ((1/(2*(n : ℝ)))*(n : ℝ)) J,hN1,hN2,
    one_smul,neg_one_smul, sub_eq_add_neg]

end YauGap.Geometry
