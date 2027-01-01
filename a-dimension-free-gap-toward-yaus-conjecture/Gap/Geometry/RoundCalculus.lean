module

public import Gap.Core.Round
public import Gap.Core.Integrability
public import Gap.Geometry.ProjectionFacts
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

/-! # Extrinsic round-sphere calculus for stationary stresses -/

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem proj_inner_swap (x u v : Amb n) :
    ⟪proj x u, v⟫_ℝ = ⟪u, proj x v⟫_ℝ := by
  rw [proj_apply, proj_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  rw [real_inner_comm x u]
  ring

theorem proj_tangent (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u : Amb n) :
    ⟪proj x u, x⟫_ℝ = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [proj_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity)]
  rw [real_inner_comm x u]
  field_simp
  ring

theorem comp_proj_of_annihilates {x : Amb n} {T : End n} (h : T x = 0) :
    T.comp (proj x) = T := by
  ext1 u
  simp [proj_apply, h]

theorem proj_comp_of_admissible {x : Amb n} {T : End n} (h : Admissible x T) :
    (proj x).comp T = T := by
  ext1 u
  simp [proj_apply, ← h.2.1 x u, h.1]

theorem trace_proj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    LinearMap.trace ℝ (Amb n) (proj x).toLinearMap = ((n : ℝ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [proj, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    map_sub, map_smul, smul_eq_mul]
  change (LinearMap.trace ℝ (Amb n)) (LinearMap.id) -
    (n : ℝ)⁻¹ * (LinearMap.trace ℝ (Amb n)) (((innerSL ℝ x).toLinearMap).smulRight x) = _
  rw [LinearMap.trace_id, LinearMap.trace_smulRight]
  change (Module.finrank ℝ (Amb n) : ℝ) - (n : ℝ)⁻¹ * ⟪x, x⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity), inv_mul_cancel₀ hn0]
  simp
  ring

theorem trace_complement (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hA : Admissible x (A x)) :
    LinearMap.trace ℝ (Amb n) (complement A x).toLinearMap = 1 := by
  simp only [complement, ContinuousLinearMap.toLinearMap_sub, map_sub, trace_proj hn hx, hA.2.2.2.2]
  ring

theorem contDiff_gradS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradS f) := by
  have hg : ContDiff ℝ ∞ (gradient f) :=
    (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hf.fderiv_right (by simp))
  change ContDiff ℝ ∞ (fun x => gradient f x -
    (n : ℝ)⁻¹ • (⟪x, gradient f x⟫_ℝ • x))
  exact hg.sub ((ContDiff.inner ℝ contDiff_id hg).smul contDiff_id |>.const_smul _)

theorem trace_covD_stress {x : Amb n} {Y : Amb n → Amb n} (hA : Admissible x (A x)) :
    LinearMap.trace ℝ (Amb n) ((A x).comp (covD Y x)).toLinearMap =
      stressDivTest A Y x := by
  unfold covD stressDivTest
  rw [← ContinuousLinearMap.comp_assoc, comp_proj_of_annihilates hA.1]
  simp only [ContinuousLinearMap.toLinearMap_comp]
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' (proj x).toLinearMap]
  have h : (proj x).toLinearMap.comp (A x).toLinearMap = (A x).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (proj_comp_of_admissible hA)
  rw [← LinearMap.comp_assoc, h]

/-- Stationarity applied to the gradient of an arbitrary smooth common test. -/
theorem integral_Lop_zero (hn : 0 < n) (hA : IsStress τ A) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (∫ x, Lop A f x ∂τ) = 0 := by
  have hs := hA.2.2.2.2 (gradS f) (contDiff_gradS hf)
      (fun x hx => proj_tangent hn hx (gradient f x))
  have heq : (fun x => Lop A f x) =ᵐ[τ] fun x => -stressDivTest A (gradS f) x :=
    hA.2.2.2.1.mono fun x hx => by
      change -(LinearMap.trace ℝ (Amb n) ((A x).comp (covD (gradS f) x)).toLinearMap) = _
      rw [trace_covD_stress hx]
  rw [integral_congr_ae heq, integral_neg, hs, neg_zero]

/-- The pointwise Leibniz rule underlying Green's formula for the stress. -/
theorem stress_product_grad (f g : Amb n → ℝ) {x : Amb n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hA : Admissible x (A x)) :
    stressDivTest A (fun y => g y • gradS f y) x =
      ⟪A x (gradient f x), gradient g x⟫_ℝ - g x * Lop A f x := by
  have hd : DifferentiableAt ℝ (gradS f) x := (contDiff_gradS hf).differentiable (by simp) x
  have hdg : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hrank :
      ((A x).comp ((fderiv ℝ g x).smulRight (gradS f x))).toLinearMap =
        (fderiv ℝ g x).toLinearMap.smulRight (A x (gradS f x)) := by
    ext v
    simp
  unfold stressDivTest
  rw [fderiv_fun_smul hdg hd, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add,
    map_add, hrank, LinearMap.trace_smulRight, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  have hproj : A x (gradS f x) = A x (gradient f x) :=
    DFunLike.congr_fun (comp_proj_of_annihilates hA.1) _
  change _ + fderiv ℝ g x (A x (gradS f x)) = _
  rw [hproj, ← inner_gradient_left, real_inner_comm (A x (gradient f x)), Lop, hessS,
    trace_covD_stress hA, stressDivTest]
  ring


/-- Bilinear mixed energy, with the same stress and the same ambient restrictions. -/
def mixedEnergy (τ : Measure (Amb n)) (A : Amb n → End n) (f g : Amb n → ℝ) : ℝ :=
  ∫ x, ⟪A x (gradient f x), gradient g x⟫_ℝ ∂τ

theorem continuous_proj : Continuous (fun x : Amb n => proj x) := by
  have hInner : Continuous (fun x : Amb n => innerSL ℝ x) := (innerSL ℝ).continuous
  unfold proj
  have hc := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp hInner).clm_apply continuous_id
  have heq : (fun x : Amb n => ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)) (innerSL ℝ x)) x) =
      fun x => (innerSL ℝ x).smulRight x := by
    funext x
    ext1 y
    rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  change Continuous (fun x : Amb n => ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)) (innerSL ℝ x)) x) at hc
  rw [heq] at hc
  exact continuous_const.sub (hc.const_smul (n : ℝ)⁻¹)

theorem continuous_Lop (hA : Continuous A) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (Lop A f) := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hder := (contDiff_gradS hf).continuous_fderiv (by simp)
  have heval (i : Fin (n + 2)) :
      Continuous (fun x => ⟪b i, A x (proj x (fderiv ℝ (gradS f) x (proj x (b i))))⟫_ℝ) :=
    continuous_const.inner (hA.clm_apply (continuous_proj.clm_apply
      (hder.clm_apply (continuous_proj.clm_apply continuous_const))))
  convert (continuous_finsetSum Finset.univ fun i _ => heval i).neg using 1
  ext1 x
  exact congrArg Neg.neg (trace_in_orthonormal_basis b ((A x).comp (hessS f x)))

/-- Integration by parts for the actual stress operator with continuous stress. -/
theorem mixedEnergy_eq_integral_Lop_of_continuous (hn : 0 < n)
    (hStress : IsStress τ A) (hA : Continuous A)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixedEnergy τ A f g = ∫ x, g x * Lop A f x ∂τ := by
  let μ := τ
  have hsmooth : ContDiff ℝ ∞ (fun x => g x • gradS f x) := hg.smul (contDiff_gradS hf)
  have hs := hStress.2.2.2.2 _ hsmooth (fun x hx => by
    rw [real_inner_smul_left, gradS, proj_tangent hn hx, mul_zero])
  have hchange : (fun x => stressDivTest A (fun y => g y • gradS f y) x) =ᵐ[μ]
      fun x => ⟪A x (gradient f x), gradient g x⟫_ℝ - g x * Lop A f x :=
    hStress.2.2.2.1.mono fun x hx => stress_product_grad f g hf hg hx
  have hcont (p : Amb n → ℝ) (hp : ContDiff ℝ ∞ p) : Continuous (gradient p) :=
    (toDual ℝ (Amb n)).symm.continuous.comp (hp.continuous_fderiv (by simp))
  have hi : Integrable (fun x => ⟪A x (gradient f x), gradient g x⟫_ℝ) μ :=
    hStress.integrable ((hA.clm_apply (hcont f hf)).inner (hcont g hg))
  have hj : Integrable (fun x => g x * Lop A f x) μ :=
    hStress.integrable (hg.continuous.mul (continuous_Lop hA hf))
  change (∫ x, stressDivTest A (fun y => g y • gradS f y) x ∂μ) = 0 at hs
  rw [integral_congr_ae hchange, integral_sub hi hj] at hs
  exact sub_eq_zero.mp hs

/-- Smooth positive pairs are a special case of the actual stress Green identity. -/
theorem mixedEnergy_eq_integral_Lop (hn : 0 < n) {ρ : Amb n → ℝ}
    (h : SmoothPair ρ A) {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixedEnergy (weighted ρ) A f g = ∫ x, g x * Lop A f x ∂weighted ρ :=
  mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hg

end YauGap.Geometry
