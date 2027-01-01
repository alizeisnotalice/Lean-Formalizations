module

public import Gap.Recovery.WeightedRotationMoment
public import Gap.Angular.KillingBivectorIdentity
public import Gap.Geometry.TensorLieDivergence

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- Commutation with a literal infinitesimal ambient rotation, for scalar
heat at positive physical time. -/
theorem round_heat_commutes_planeKilling (hn : 0 < n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) (x u v : Amb n) :
    fderiv ℝ (heatApply (kernel n) t f) x (planeKilling u v x) =
      heatApply (kernel n) t (fun y => fderiv ℝ f y (planeKilling u v y)) x := by
  let G := fun z => coordinateRotation u v z
  let X := planeKilling u v
  let K := kernel n t x
  let F := fun (A : End n) (y : Amb n) => f (A y)
  let T := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hT : ∀ᵐ y ∂round n, y ∈ T := (round_support n).mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hf.comp (contDiff_fst.clm_apply contDiff_snd)
  have hFc : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ T) :=
    (hF.of_le (by simp)).contDiffOn
  have hk : Integrable K (round n) :=
    (Smoothing.round_param n).integrable (kernel_slice hn ht x).continuous
  have hInt := hasFDerivAt_weighted_integral_compact_support (round n) (isCompact_sphere _ _) hT
    isOpen_univ hFc hk (mem_univ (1 : End n))
  let D := fun y => fderiv ℝ (fun (A : End n) => F A y) 1
  have hD : Continuous D := by
    have H := contDiff_fderiv_prod_left hF (1 : End n)
    exact H.continuous
  have hDInt := integrable_smul_of_continuousOn_compact_support (F := D)
    (isCompact_sphere (0 : Amb n) _) hT hD.continuousOn hk
  have hCurve := coordinateRotation_end_derivative_zero u v
  have hG0 : (G 0 : End n) = 1 := congrArg (fun U : TensorRotationGroup n => (U : End n))
    (coordinateRotation_zero u v)
  have hInt' : HasFDerivAt (fun A : End n => ∫ y, K y • F A y ∂round n)
      (∫ y, K y • D y ∂round n) ((G 0 : End n)) := by simpa only [hG0] using hInt
  have hLeft := hInt'.comp_hasDerivAt 0 hCurve
  let ev : (End n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hEval : (∫ y, K y • D y ∂round n) X =
      heatApply (kernel n) t (fun y => fderiv ℝ f y (X y)) x := by
    change ev (∫ y, K y • D y ∂round n) = _
    have hComm := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ)
      (μ := round n) ev (φ := fun y => K y • D y) hDInt
    rw [← hComm]
    simp only [heatApply,ite_eq_right ht.ne']
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      let E : End n →L[ℝ] Amb n := ContinuousLinearMap.apply ℝ (Amb n) y
      have hd := ((hf.differentiable (by simp) (E 1)).hasFDerivAt).comp 1 E.hasFDerivAt
      have hd₁ : E (1 : End n) = y := rfl
      rw [hd₁] at hd
      change HasFDerivAt (fun A : End n => F A y) ((fderiv ℝ f y).comp E) 1 at hd
      change ev (K y • D y) = K y*fderiv ℝ f y (X y)
      rw [map_smul]
      change K y*(D y X) = K y*fderiv ℝ f y (X y)
      rw [show D y = (fderiv ℝ f y).comp E from hd.fderiv]
      rfl
  have hRightCurve := coordinateRotation_curve_derivative_zero u v x
  have hx0 : (G 0 : End n) x = x := by rw [hG0]; rfl
  have hRight := ((((heat_solves hn hf).2.1 t ht).differentiable (by simp)
    ((G 0 : End n) x)).hasFDerivAt).comp_hasDerivAt 0 hRightCurve
  rw [hx0] at hRight
  have he : (fun z => ∫ y, K y • F (G z : End n) y ∂round n) =
      fun z => heatApply (kernel n) t f ((G z : End n) x) := by
    funext z
    have H := round_heat_equivariant hn ht (G z) hf.continuous x
    simpa only [heatApply,ite_eq_right ht.ne',smul_eq_mul,F,K] using H
  change HasDerivAt (fun z => ∫ y, K y • F (G z : End n) y ∂round n)
    ((∫ y, K y • D y ∂round n) X) 0 at hLeft
  rw [he,hEval] at hLeft
  exact hRight.unique hLeft

/-- Componentwise heat in a fixed ambient bivector coordinate space. -/
def fixedBivectorHeat (n : ℕ) (t : ℝ) (V : Amb n → Amb n ⊗[ℝ] Amb n) (x : Amb n) :
    Amb n ⊗[ℝ] Amb n :=
  ∫ y, kernel n t x y • V y ∂round n

/-- The bivector of the scalar heat gradient equals the componentwise heat
of the original bivector. This is the commutation in (M:35). -/
theorem round_heat_fixedBivector_gradient (hn : 0 < n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    sphereBivector n x (gradS (heatApply (kernel n) t f) x) =
      fixedBivectorHeat n t (fun y => sphereBivector n y (gradS f y)) x := by
  let K := kernel n t x
  let Φ := fun y => sphereBivector n y (gradS f y)
  have hi : Integrable (fun y => K y • Φ y) (round n) :=
    (Smoothing.round_param n).integrable ((kernel_slice hn ht x).continuous.smul
      (sphereBivector_continuous continuous_id (contDiff_gradS hf).continuous))
  apply tensor_eq_of_pairings
  intro u v
  let L := innerSL ℝ (u ⊗ₜ[ℝ] v)
  have he : ⟪(∫ y, K y • Φ y ∂round n), u ⊗ₜ[ℝ] v⟫_ℝ =
      ∫ y, ⟪K y • Φ y, u ⊗ₜ[ℝ] v⟫_ℝ ∂round n := by
    simp_rw [real_inner_comm (u ⊗ₜ[ℝ] v) _]
    exact (L.integral_comp_comm hi).symm
  change _ = ⟪(∫ y, K y • Φ y ∂round n), u ⊗ₜ[ℝ] v⟫_ℝ
  rw [he,sphereBivector_pairing,inner_gradS_planeKilling,round_heat_commutes_planeKilling hn hf ht,
    heatApply,ite_eq_right ht.ne',← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change _ = ⟪K y • sphereBivector n y (gradS f y), u ⊗ₜ[ℝ] v⟫_ℝ
    rw [real_inner_smul_left (sphereBivector n y (gradS f y)) (u ⊗ₜ[ℝ] v) (K y),
      sphereBivector_pairing,inner_gradS_planeKilling]
    ring

end YauGap.Recovery
