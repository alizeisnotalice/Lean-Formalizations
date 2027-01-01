module

public import Gap.Recovery.DisplacementEuclidean

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The spherical derivative energy of a fixed ambient Hilbert-valued
function, in an ambient orthonormal basis and with tangent projection. -/
def fixedSpaceGradientEnergy (F : Amb n → V) (x : Amb n) : ℝ :=
  ∑ i, ‖fderiv ℝ F x (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))‖^2

theorem fixedSpaceGradientEnergy_continuous {F : Amb n → V} (hF : ContDiff ℝ ∞ F) :
    Continuous (fixedSpaceGradientEnergy F) := by
  apply continuous_finsetSum _
  intro i _
  exact ((hF.continuous_fderiv (by simp)).clm_apply
    (contDiff_proj.continuous.clm_apply continuous_const)).norm.pow 2

/-- Parseval in both source and target spaces identifies the coordinate
energy used in (M:31) with the tensor of projected derivatives. -/
theorem roundEuclideanEnergy_eq_integral_derivative {F : Amb n → EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ ∞ F) :
    roundEuclideanEnergy F = ∫ x, fixedSpaceGradientEnergy F x ∂round n := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let f := fun i (x : Amb n) => F x i
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := by
    let A : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    exact A.contDiff.comp hF
  have hI (i : ι) : Integrable (fun x => ‖gradS (f i) x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((contDiff_gradS (hf i)).continuous.norm.pow 2)
  change (∑ i, ∫ x, ‖gradS (f i) x‖^2 ∂round n) = _
  rw [← integral_finsetSum Finset.univ (fun i _ => hI i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hCoord (i : ι) (a : Amb n) :
        ⟪gradS (f i) x,a⟫_ℝ = (fderiv ℝ F x (proj x a)) i := by
      rw [gradS,proj_inner_swap,inner_gradient_left]
      let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
      have h := (L.hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (f i) x = L.comp (fderiv ℝ F x) at h
      rw [h]
      rfl
    have hNorm (i : ι) : ‖gradS (f i) x‖^2 = ∑ j, (fderiv ℝ F x (proj x (e j)) i)^2 := by
      have hp := e.sum_sq_norm_inner_left (gradS (f i) x)
      simp_rw [hCoord,Real.norm_eq_abs,sq_abs] at hp
      exact hp.symm
    change (∑ i,‖gradS (f i) x‖^2) = ∑ j, ‖fderiv ℝ F x (proj x (e j))‖^2
    simp_rw [hNorm,EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_comm

variable [FiniteDimensional ℝ V]

/-- The coordinate-independent form of (M:31) for a finite-dimensional
Hilbert-valued field, including the actual fixed bivectors. -/
theorem round_heat_hilbert_displacement_trace (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {F : Amb n → V} (hF : ContDiff ℝ ∞ F)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    (∫ y, ∫ x, kernel n t y x * ‖F x-F y‖^2 ∂round n ∂μ) ≤
      (2 + 2/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * t^(1-β) *
        (∫ x, fixedSpaceGradientEnergy F x ∂round n) := by
  let L := (stdOrthonormalBasis ℝ V).repr
  let G := fun x => L (F x)
  have hG : ContDiff ℝ ∞ G := L.toContinuousLinearEquiv.contDiff.comp hF
  have hStep (x : Amb n) : fixedSpaceGradientEnergy G x = fixedSpaceGradientEnergy F x := by
    unfold fixedSpaceGradientEnergy
    apply Finset.sum_congr rfl
    intro i _
    let A := L.toContinuousLinearEquiv.toContinuousLinearMap
    have hd : fderiv ℝ G x = A.comp (fderiv ℝ F x) :=
      (A.hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hd]
    let y := fderiv ℝ F x (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))
    change ‖L y‖^2 = ‖y‖^2
    exact congrArg (fun a : ℝ => a^2) (L.norm_map y)
  have h := round_heat_euclidean_displacement_trace hn hμ hG hD hβ ht htT hDensity
  rw [roundEuclideanEnergy_eq_integral_derivative hG] at h
  simp_rw [hStep] at h
  convert h using 1
  simp only [G,← map_sub,L.norm_map]

/-- The same Parseval bridge gives (M:32) on any fixed ambient Hilbert
space of finite dimension. -/
theorem round_heat_hilbert_displacement_moment (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) {F : Amb n → V} (hF : ContDiff ℝ ∞ F)
    {D β T r q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hr : 0 < r) (hrT : r ≤ T) (hq : 0 < q) (hqT : q ≤ T)
    (hDensity : ∀ l > 0, l ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-β)) :
    (∫ y, ∫ x, kernel n r y x * ‖F x‖^2 ∂round n ∂μ) ≤
      (2 + 12/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * q^(1-β) *
        (∫ x, fixedSpaceGradientEnergy F x ∂round n) + 4*D*q^(-β)*(∫ x, ‖F x‖^2 ∂round n) := by
  let L := (stdOrthonormalBasis ℝ V).repr
  let G := fun x => L (F x)
  have hG : ContDiff ℝ ∞ G := L.toContinuousLinearEquiv.contDiff.comp hF
  have hStep (x : Amb n) : fixedSpaceGradientEnergy G x = fixedSpaceGradientEnergy F x := by
    unfold fixedSpaceGradientEnergy
    apply Finset.sum_congr rfl
    intro i _
    let A := L.toContinuousLinearEquiv.toContinuousLinearMap
    have hd : fderiv ℝ G x = A.comp (fderiv ℝ F x) :=
      (A.hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hd]
    let y := fderiv ℝ F x (proj x (EuclideanSpace.basisFun (Fin (n+2)) ℝ i))
    change ‖L y‖^2 = ‖y‖^2
    exact congrArg (fun a : ℝ => a^2) (L.norm_map y)
  have h := round_heat_euclidean_displacement_moment hn hμ hG hD hβ₀ hβ hr hrT hq hqT hDensity
  rw [roundEuclideanEnergy_eq_integral_derivative hG] at h
  simpa only [hStep,G,L.norm_map] using h

end YauGap.Recovery
