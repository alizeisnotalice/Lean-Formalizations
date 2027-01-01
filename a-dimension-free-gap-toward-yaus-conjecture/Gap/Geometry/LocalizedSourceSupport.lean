module

public import Gap.Geometry.LocalSourceMeasurability

/-! # Derivative sources retain the closed physical support of their charge -/

@[expose] public noncomputable section

open Filter Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ}

theorem fderiv_eq_near_round_tangent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 0 < n) {f g : Amb n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {O : Set (Amb n)} (hO : IsOpen O) (he : ∀ x ∈ O, ‖x‖ = Real.sqrt n → f x = g x)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxO : x ∈ O) (hu : ⟪u,x⟫_ℝ = 0) :
    fderiv ℝ f x u = fderiv ℝ g x u := by
  let a := (n : ℝ)⁻¹ • x
  let γ := fun t => (coordinateRotation a u t : End n) x
  have hG0 : γ 0 = x := by unfold γ; rw [coordinateRotation_zero]; rfl
  have hK : planeKilling a u x = u := by
    rw [show a = (n : ℝ)⁻¹ • x from rfl,planeKilling_smul_first]
    exact (planeKilling_horizontal hn hx hu).1
  have hγ : HasDerivAt γ u 0 := hK ▸ coordinateRotation_curve_derivative_zero a u x
  have hfd := ((hf.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
  have hgd := ((hg.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
  have hEq : f ∘ γ =ᶠ[𝓝 0] g ∘ γ := by
    have hM : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ O := hγ.continuousAt (hO.mem_nhds (hG0 ▸ hxO))
    filter_upwards [hM] with t ht
    exact he (γ t) ht ((Unitary.norm_map (coordinateRotation a u t) x).trans hx)
  have hfd' := hfd.congr_of_eventuallyEq hEq.symm
  rw [hG0] at hfd' hgd
  exact hfd'.unique hgd

theorem gradS_zero_near_round_zero (hn : 0 < n) {g : Amb n → ℝ}
    (hg : ContDiff ℝ ∞ g) {O : Set (Amb n)} (hO : IsOpen O)
    (he : ∀ x ∈ O, ‖x‖ = Real.sqrt n → g x = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxO : x ∈ O) : gradS g x = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_zero_left,gradS,proj_inner_swap,inner_gradient_left,
    fderiv_eq_near_round_tangent hn hg contDiff_const hO he hx hxO (proj_tangent hn hx u)]
  simp

theorem localized_round_nonnegative_zero_gradient (hn : 0 < n) {g : Amb n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hp : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ g y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (h0 : g x = 0) : gradS g x = 0 := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_zero_left,gradS,proj_inner_swap,inner_gradient_left]
  let v := proj x u
  let a := (n : ℝ)⁻¹ • x
  let γ := fun t => (coordinateRotation a v t : End n) x
  have hG0 : γ 0 = x := by unfold γ; rw [coordinateRotation_zero]; rfl
  have hK : planeKilling a v x = v := by
    rw [show a = (n : ℝ)⁻¹ • x from rfl,planeKilling_smul_first]
    exact (planeKilling_horizontal hn hx (proj_tangent hn hx u)).1
  have hγ : HasDerivAt γ v 0 := hK ▸ coordinateRotation_curve_derivative_zero a v x
  have hd := ((hg.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
  have hMin : IsLocalMin (g ∘ γ) 0 := Eventually.of_forall fun t => by
    change g (γ 0) ≤ g (γ t)
    rw [hG0,h0]
    exact hp (γ t) ((Unitary.norm_map (coordinateRotation a v t) x).trans hx)
  rw [hG0] at hd
  exact hMin.hasDerivAt_eq_zero hd

theorem localized_charge_sources_vanish (hn : 0 < n) {ρ g : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    {O : Set (Amb n)} (hO : IsOpen O) (he : ∀ x ∈ O, ‖x‖ = Real.sqrt n → g x = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxO : x ∈ O) :
    chargeGradientSource ρ A g x = 0 ∧
      tensorCurvatureSource (normalChargeTensor ρ A g) x = 0 ∧
      roundCurlRankThree (normalChargeTensor ρ A g) x = 0 := by
  let P := normalChargeTensor ρ A g
  have hG := gradS_zero_near_round_zero hn hg hO he hx hxO
  have hP0 (y : Amb n) (hyO : y ∈ O) (hy : ‖y‖ = Real.sqrt n) : P y = 0 := by
    change (ρ y*g y) • complement A y = 0
    rw [he y hyO hy,mul_zero]
    module
  refine ⟨by simp [chargeGradientSource,hG],?_,?_⟩
  · change tensorCurvatureSource P x = 0
    have htr : roundTensorTrace P x = 0 := by
      unfold roundTensorTrace
      rw [hP0 x hxO hx]
      simp
    rw [tensorCurvatureSource,hP0 x hxO hx,htr]
    module
  · have hD (u : Amb n) : covDTensor P x u = 0 := by
      have hPs : ContDiff ℝ ∞ P := normalChargeTensor_smooth pair hg
      have hd := fderiv_eq_near_round_tangent hn hPs
        contDiff_const hO hP0 hx hxO (proj_tangent hn hx u)
      simp [covDTensor,hd]
    apply rankThree_ext
    intros a b c
    obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
    rw [roundCurlRankThree,← hL,map_sub,hL,hL,rankThreeSwap12_pair,
      covariantRankThree_pair,covariantRankThree_pair,hD,hD]
    simp [← hL]

end YauGap.Geometry
