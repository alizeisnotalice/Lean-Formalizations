module

public import Gap.Recovery.WeakBivectorDerivative
public import Gap.Recovery.WeakHilbertJet
public import Gap.Recovery.WeakDetectorGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Moving Selection TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

abbrev FixedBivectors (n : ℕ) := Amb n ⊗[ℝ] Amb n

private def bivectorFieldFiber (n : ℕ) :
    Amb n →L[ℝ] Amb n →L[ℝ] FixedBivectors n :=
  ((Real.sqrt 2)⁻¹ •
    (TensorProduct.mkL ℝ (Amb n) (Amb n) - (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
      ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))

def tensorColumn (i : Fin (n+2)) : Geometry.TensorCoordinates n →L[ℝ] Amb n :=
  ({toFun := fun Z => WithLp.toLp 2 (fun j => Z (i,j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl} : Geometry.TensorCoordinates n →ₗ[ℝ] Amb n).toContinuousLinearMap

theorem tensorColumn_coordinates (i : Fin (n+2)) (Z : End n) :
    tensorColumn i (Geometry.tensorCoordinates Z) =
      Z (EuclideanSpace.basisFun (Fin (n+2)) ℝ i) := by
  ext j
  change ⟪EuclideanSpace.basisFun (Fin (n+2)) ℝ j,
    Z (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)⟫_ℝ = _
  rw [real_inner_comm,EuclideanSpace.inner_basisFun_real]

/-- The real physical bivector and its genuine weak spherical jet. -/
theorem volumeFixedHilbertHOne_bivector (hn : 0 < n)
    {Y : Amb n → Amb n} {dY : Amb n → Geometry.TensorCoordinates n}
    (h : VolumeTangentVectorHOne Y dY) (c : ℝ) :
    VolumeFixedHilbertHOne (fun x => c • sphereBivector n x (Y x))
      (fun x i => c • (sphereBivector n x (tensorColumn i (dY x))+
        sphereBivector n (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)) (Y x))) := by
  obtain ⟨hY,hD,U,hU,hTan,hMass,hGrad⟩ := h
  let μ := round n
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let V := fun j x => Geometry.tensorCoordinates (covD (U j) x)
  let L := c • bivectorFieldFiber n
  let F := fun x => L x (Y x)
  let Φ := fun j x => L x (U j x)
  let A := fun (i : Fin (n+2)) x => (L x).comp (tensorColumn i)
  let B := fun (i : Fin (n+2)) x => L (proj x (e i))
  let D := fun x i => A i x (dY x) + B i x (Y x)
  have hΦ (j : ℕ) : ContDiff ℝ ∞ (Φ j) := L.contDiff.clm_apply (hU j)
  have hUL (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  have hVL (j : ℕ) : MemLp (V j) 2 μ :=
    memLp_roundSupport (round_support n)
      ((tensorCoordinatesCLM n).continuous.comp (contDiff_covD (hU j)).continuous)
  have hYlim := tendsto_toLp_of_norm_sq_difference hUL hY hMass
  have hVlim := tendsto_toLp_of_norm_sq_difference hVL hD hGrad
  let J := roundContinuousFiber L L.continuous
  have hFj (j : ℕ) : J ((hUL j).toLp (U j)) =ᵐ[μ] Φ j :=
    (roundContinuousFiber_ae L L.continuous _).trans ((hUL j).coeFn_toLp.mono fun x hx => congrArg (L x) hx)
  have hF : J (hY.toLp Y) =ᵐ[μ] F :=
    (roundContinuousFiber_ae L L.continuous _).trans (hY.coeFn_toLp.mono fun x hx => congrArg (L x) hx)
  have hA (i : Fin (n+2)) : Continuous (A i) := L.continuous.clm_comp continuous_const
  have hB (i : Fin (n+2)) : Continuous (B i) :=
    L.continuous.comp (continuous_proj.clm_apply continuous_const)
  let P := fun i => roundContinuousFiber (A i) (hA i)
  let Q := fun i => roundContinuousFiber (B i) (hB i)
  let z := fun i => P i (hD.toLp dY)+Q i (hY.toLp Y)
  let z₀ := fun (i : Fin (n+2)) j => P i ((hVL j).toLp (V j))+Q i ((hUL j).toLp (U j))
  have hz (i : Fin (n+2)) : z i =ᵐ[μ] fun x => D x i := by
    filter_upwards [Lp.coeFn_add (P i (hD.toLp dY)) (Q i (hY.toLp Y)),
      roundContinuousFiber_ae (A i) (hA i) (hD.toLp dY),
      roundContinuousFiber_ae (B i) (hB i) (hY.toLp Y),hD.coeFn_toLp,hY.coeFn_toLp]
      with x h₁ h₂ h₃ h₄ h₅
    change (P i (hD.toLp dY)+Q i (hY.toLp Y)) x = _
    rw [h₁,Pi.add_apply,h₂,h₃,h₄,h₅]
  have hz₀ (i : Fin (n+2)) (j : ℕ) : z₀ i j =ᵐ[μ]
      fun x => fderiv ℝ (Φ j) x (proj x (e i)) := by
    filter_upwards [Lp.coeFn_add (P i ((hVL j).toLp (V j))) (Q i ((hUL j).toLp (U j))),
      roundContinuousFiber_ae (A i) (hA i) ((hVL j).toLp (V j)),
      roundContinuousFiber_ae (B i) (hB i) ((hUL j).toLp (U j)),(hVL j).coeFn_toLp,
      (hUL j).coeFn_toLp,round_support n] with x h₁ h₂ h₃ h₄ h₅ hx
    change (P i ((hVL j).toLp (V j))+Q i ((hUL j).toLp (U j))) x = _
    rw [h₁,Pi.add_apply,h₂,h₃,h₄,h₅]
    have hEq : Φ j = c • (fun x => sphereBivector n x (U j x)) := rfl
    rw [hEq,fderiv_const_smul_field]
    change L x (tensorColumn i (Geometry.tensorCoordinates (covD (U j) x)))+
      L (proj x (e i)) (U j x) = c • fderiv ℝ (fun y => sphereBivector n y (U j y)) x (proj x (e i))
    rw [tensorColumn_coordinates,round_bivector_field_derivative hn (hU j) (hTan j) hx]
    exact (smul_add c (sphereBivector n x (covD (U j) x (e i)))
      (sphereBivector n (proj x (e i)) (U j x))).symm
  have hM := roundLp_sq_error_of_limit (J.continuous.continuousAt.tendsto.comp hYlim) hFj hF
  have hE (i : Fin (n+2)) : Tendsto (z₀ i) atTop (𝓝 (z i)) :=
    ((P i).continuous.continuousAt.tendsto.comp hVlim).add
      ((Q i).continuous.continuousAt.tendsto.comp hYlim)
  have hG := fun i => roundLp_sq_error_of_limit (hE i) (hz₀ i) (hz i)
  have hG' (i : Fin (n+2)) (x : Amb n) : D x i =
      c • (sphereBivector n x (tensorColumn i (dY x))+
        sphereBivector n (proj x (e i)) (Y x)) := by
    change c • sphereBivector n x (tensorColumn i (dY x))+
      c • sphereBivector n (proj x (e i)) (Y x) = _
    exact (smul_add _ _ _).symm
  simp only [hG'] at hG
  exact ⟨(Lp.memLp (J (hY.toLp Y))).ae_eq hF,
    fun i => (Lp.memLp (z i)).ae_eq ((hz i).mono fun x hx => hx.trans (hG' i x)),
    Φ,hΦ,hM,hG⟩

/-- Weak spherical bivector jet of an actual second-order graph value. -/
theorem roundH2_fixedBivector_jet (hn : 0 < n) (U : RoundDomain n) (c : ℝ) :
    VolumeFixedHilbertHOne (fun x => c • sphereBivector n x (roundH2Gradient U x))
      (fun x i => c • fixedBivectorJet x (roundH2Gradient U x) (roundH2Hess U x)
        (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)) := by
  have h := volumeFixedHilbertHOne_bivector hn (roundH2_gradient_volumeTangentVectorHOne hn U) c
  simpa only [tensorColumn_coordinates,fixedBivectorJet] using h

end YauGap.Recovery
