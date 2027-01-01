module

public import Gap.Angular.KillingStationarity
public import Gap.Angular.MeasurableNormalLaw
public import YauGap.Rotation.ExponentialGeometry

open MeasureTheory NormedSpace
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace YauGap

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

/-- Differentiating simultaneous rotational invariance gives the two
opposite kernel derivatives in a coordinate Killing direction. -/
theorem kernel_Killing_antisymmetry (K : Amb n × Amb n → ℝ) (x y u v : Amb n)
    (hK : DifferentiableAt ℝ K (x,y))
    (hInv : ∀ t : ℝ, K (exp (t • planeKilling u v) x, exp (t • planeKilling u v) y) = K (x,y)) :
    fderiv ℝ K (x,y) (planeKilling u v x, planeKilling u v y) = 0 := by
  let S := planeKilling u v
  have hx := Rotation.hasDerivAt_skew_exp_apply S x 0
  have hy := Rotation.hasDerivAt_skew_exp_apply S y 0
  have hz (z : Amb n) : exp ((0 : ℝ) • S) z = z := by rw [zero_smul, exp_zero]; rfl
  rw [hz x] at hx
  rw [hz y] at hy
  have hpair : HasDerivAt (fun t : ℝ ↦ (exp (t • S) x, exp (t • S) y)) (S x, S y) 0 :=
    hx.prodMk hy
  have hKD : HasFDerivAt K (fderiv ℝ K (x,y)) (exp ((0 : ℝ) • S) x, exp ((0 : ℝ) • S) y) := by
    rw [hz x, hz y]
    exact hK.hasFDerivAt
  have hd := hKD.comp_hasDerivAt 0 hpair
  have he : K ∘ (fun t : ℝ ↦ (exp (t • S) x, exp (t • S) y)) = fun _ ↦ K (x,y) :=
    funext hInv
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 (K (x,y)))

/-- One coordinate of the Killing decomposition, once the actual kernel
derivative is interchanged with integration. The integration by parts in
the tangential stress is discharged by distributional stationarity. -/
theorem KillingDecomposition_component
    (h : IsStress τ A) (u v : Amb n) {F K : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hK : ContDiff ℝ ∞ K)
    (hiF : Integrable (fun y ↦ K y * fderiv ℝ F y (A y (planeKilling u v y))) τ)
    (hiK : Integrable (fun y ↦ F y * fderiv ℝ K y (A y (planeKilling u v y))) τ)
    (hiN : Integrable (fun y ↦ F y * fderiv ℝ K y (complement A y (planeKilling u v y))) τ)
    (derivative : ℝ)
    (hkern : derivative = -(∫ y, F y * fderiv ℝ K y (planeKilling u v y) ∂τ)) :
    derivative =
      (∫ y, K y * fderiv ℝ F y (A y (planeKilling u v y)) ∂τ) -
      (∫ y, F y * fderiv ℝ K y (complement A y (planeKilling u v y)) ∂τ) := by
  have hp (y : Amb n) :
      A y (planeKilling u v y) + complement A y (planeKilling u v y) = planeKilling u v y := by
    have ht : ⟪y, planeKilling u v y⟫ = 0 :=
      (real_inner_comm y (planeKilling u v y)).symm.trans (planeKilling_tangent u v y)
    change _ + (proj y (planeKilling u v y) - _) = _
    rw [proj_apply, ht, zero_smul, smul_zero, sub_zero]
    change A y (planeKilling u v y) + (planeKilling u v y - A y (planeKilling u v y)) = _
    rw [add_comm, sub_add_cancel]
  have hsplit : (∫ y, F y * fderiv ℝ K y (planeKilling u v y) ∂τ) =
      ∫ y, F y * fderiv ℝ K y (A y (planeKilling u v y)) +
        F y * fderiv ℝ K y (complement A y (planeKilling u v y)) ∂τ := by
    apply integral_congr_ae
    filter_upwards [] with y
    conv_lhs => rw [← hp y, map_add, mul_add]
  rw [hkern, hsplit, integral_add hiK hiN, stationary_Killing_IBP h u v hF hK hiF hiK]
  ring

end YauGap

namespace YauGap

variable {n : ℕ}

/-- Linearity splits the derivative of a joint kernel into its two partial
derivatives, evaluated in the actual ambient directions. -/
theorem kernel_fderiv_pair (K : Amb n × Amb n → ℝ) (x y u v : Amb n)
    (hK : DifferentiableAt ℝ K (x,y)) :
    fderiv ℝ K (x,y) (u,v) =
      fderiv ℝ (fun a ↦ K (a,y)) x u + fderiv ℝ (fun b ↦ K (x,b)) y v := by
  have hx : HasFDerivAt (fun a : Amb n ↦ (a,y)) ((ContinuousLinearMap.id ℝ (Amb n)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hy : HasFDerivAt (fun b : Amb n ↦ (x,b)) ((0 : End n).prod (ContinuousLinearMap.id ℝ (Amb n))) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hdx := (hK.hasFDerivAt.comp x hx).fderiv
  have hdy := (hK.hasFDerivAt.comp y hy).fderiv
  change fderiv ℝ (fun a ↦ K (a,y)) x = _ at hdx
  change fderiv ℝ (fun b ↦ K (x,b)) y = _ at hdy
  rw [hdx, hdy]
  change _ = fderiv ℝ K (x,y) (u,0) + fderiv ℝ K (x,y) (0,v)
  rw [← map_add]
  congr 1
  simp

theorem kernel_partials_Killing_antisymmetry (K : Amb n × Amb n → ℝ) (x y u v : Amb n)
    (hK : DifferentiableAt ℝ K (x,y))
    (hInv : ∀ t : ℝ, K (exp (t • planeKilling u v) x, exp (t • planeKilling u v) y) = K (x,y)) :
    fderiv ℝ (fun a ↦ K (a,y)) x (planeKilling u v x) =
      -fderiv ℝ (fun b ↦ K (x,b)) y (planeKilling u v y) := by
  have h := kernel_Killing_antisymmetry K x y u v hK hInv
  rw [kernel_fderiv_pair K x y _ _ hK] at h
  linarith only [h]

/-- A normal-sampling law with the actual complementary second moment
recovers every differentiated normal kernel component. -/
theorem sampleKilling_moment {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (ν : ι → Amb n) (B : End n) (T : Amb n →L[ℝ] ℝ)
    (x u v : Amb n)
    (hB : (∑ i, p i • InnerProductSpace.rankOne ℝ (ν i) (ν i)) = B) :
    (∑ i, p i * T (ν i) * ⟪bivector x (ν i), bivector u v⟫) =
      T (B (planeKilling u v x)) := by
  rw [← hB, _root_.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = T (p i • (InnerProductSpace.rankOne ℝ (ν i) (ν i)) (planeKilling u v x))
  rw [bivector_coordinate, InnerProductSpace.rankOne_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, real_inner_comm (ν i) (planeKilling u v x)]
  ring

end YauGap
