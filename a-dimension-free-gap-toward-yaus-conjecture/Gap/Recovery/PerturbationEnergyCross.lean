module

public import Gap.Angular.ClippingQuadratic
public import Gap.Angular.LocalCaccioppoli
public import Gap.Geometry.PointwiseRoundBochner
public import Gap.Recovery.Perturbation
public import Gap.Recovery.FixedBivectorHeat
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The tangential derivative of a nonnegative smooth spherical function
vanishes at each zero, even if the ambient extension changes sign. -/
theorem round_gradient_zero_at_nonnegative_zero (hn : 0 < n)
    {V : Amb n → ℝ} (hV : ContDiff ℝ ∞ V)
    (hPos : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ V y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hx₀ : V x = 0) :
    gradS V x = 0 := by
  let w := gradS V x
  let g := fun t => coordinateRotation x w t
  let e := fun t => (g t : End n)
  have hx0 : e 0 x = x := by change (coordinateRotation x w 0 : End n) x = x; rw [coordinateRotation_zero]; rfl
  have hMin : IsLocalMin (fun t => V (e t x)) 0 := by
    refine Eventually.of_forall fun t => ?_
    change V (e 0 x) ≤ V (e t x)
    rw [hx0,hx₀]
    exact hPos _ ((Unitary.norm_map (g t) x).trans hx)
  have hd := ((hV.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0
    (coordinateRotation_curve_derivative_zero x w x)
  rw [hx0] at hd
  have hp := hMin.hasDerivAt_eq_zero hd
  have hp' : ⟪planeKilling x w x,w⟫_ℝ = 0 := (inner_gradS_planeKilling V x x w).trans hp
  have hw : ⟪w,x⟫_ℝ = 0 := proj_tangent hn hx _
  have hxN : ⟪x,x⟫_ℝ = (n:ℝ) := by rw [real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [planeKilling_apply,hxN,hw,zero_smul,sub_zero,real_inner_smul_left,real_inner_self_eq_norm_sq] at hp'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp').resolve_left (by exact_mod_cast hn.ne')))

/-- The true bilinear stress energy may be evaluated on the projected
spherical gradients. -/
theorem mixedEnergy_eq_integral_tangent_gradients
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (f g : Amb n → ℝ) :
    mixedEnergy (weighted ρ) A f g =
      ∫ x, ⟪A x (gradS f x),gradS g x⟫_ℝ ∂weighted ρ := by
  unfold mixedEnergy
  apply integral_congr_ae
  exact h.2.2.1.2.1.mono fun x hx => by
    let af := gradient f x
    let ag := gradient g x
    have hA := (h.2.2.2 x hx).2.1
    change ⟪A x af,ag⟫_ℝ = ⟪A x (proj x af),proj x ag⟫_ℝ
    simp only [proj_apply,map_sub,map_smul,hA.1,smul_zero,sub_zero,inner_sub_right,real_inner_smul_right,
      hA.2.1 af x,inner_zero_right,mul_zero]

/-- The exact weighted energy cross term at the end of (M:39). The shared
positive multiplier retains the negative intrinsic gradient term. -/
theorem actual_perturbation_energy_cross (hn : 0 < n)
    {ρ V U : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) {κ q : ℝ} (hκ : 0 < κ)
    (hκq : κ*q ≤ 1/2)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hUbound : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ U x ∧ U x ≤ 2*q)
    (hRatio : Integrable (fun x => ⟪A x (gradS V x),gradS V x⟫_ℝ/V x) (weighted ρ)) :
    let K := fun x => (1+κ*U x)*V x
    (-2)*mixedEnergy (weighted ρ) A K U ≤
      -κ*(∫ x,V x*⟪A x (gradS U x),gradS U x⟫_ℝ ∂weighted ρ) +
        (4/κ)*(∫ x,⟪A x (gradS V x),gradS V x⟫_ℝ/V x ∂weighted ρ) := by
  let τ := weighted ρ
  let a := fun x => 1+κ*U x
  let K := fun x => a x*V x
  let J := fun x => V x*⟪A x (gradS U x),gradS U x⟫_ℝ
  let R := fun x => ⟪A x (gradS V x),gradS V x⟫_ℝ/V x
  let D := fun x => ⟪A x (gradS K x),gradS U x⟫_ℝ
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hK : ContDiff ℝ ∞ K := ha.mul hV
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  have hSupport := h.2.2.1.2.1
  have hJ : Integrable J τ :=
    (memLp_roundSupport hSupport (hV.continuous.mul
      ((h.2.1.continuous.clm_apply (contDiff_gradS hU).continuous).inner (contDiff_gradS hU).continuous))).integrable (by norm_num)
  have hD : Integrable D τ :=
    (memLp_roundSupport hSupport ((h.2.1.continuous.clm_apply (contDiff_gradS hK).continuous).inner
      (contDiff_gradS hU).continuous)).integrable (by norm_num)
  change -2*mixedEnergy τ A K U ≤ -κ*(∫ x,J x ∂τ) + (4/κ)*(∫ x,R x ∂τ)
  rw [mixedEnergy_eq_integral_tangent_gradients h K U,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hJ.const_mul (-κ)) (hRatio.const_mul (4/κ))]
  refine integral_mono_ae (hD.const_mul (-2)) ((hJ.const_mul (-κ)).add (hRatio.const_mul (4/κ))) ?_
  filter_upwards [hSupport] with x hx
  let u := gradS U x
  let v := gradS V x
  let M := ⟪A x v,u⟫_ℝ
  let I := ⟪A x u,u⟫_ℝ
  let E := ⟪A x v,v⟫_ℝ
  have hA := (h.2.2.2 x hx).2.1
  have hI : 0 ≤ I := hA.2.2.1 _
  have hE : 0 ≤ E := hA.2.2.1 _
  have hMix : M^2 ≤ I*E := by
    have hCS := positiveSymmetric_CS (A x) hA.2.1 hA.2.2.1 v u
    simpa only [mul_comm I E] using hCS
  have ha₀ : 0 ≤ a x := by unfold a; have := (hUbound x hx).1; positivity
  have ha₁ : a x ≤ 2 := by
    have he := mul_le_mul_of_nonneg_left (hUbound x hx).2 hκ.le
    change 1+κ*U x ≤ 2
    nlinarith only [he,hκq]
  have hZero : V x = 0 → M = 0 := fun hVx => by
    have hz : v = 0 := round_gradient_zero_at_nonnegative_zero hn hV hVpos hx hVx
    unfold M
    rw [hz,map_zero,inner_zero_left]
  have hGrad : gradS a x = κ • u := by
    let b : Amb n → ℝ := fun _ => 1
    have hb : ContDiff ℝ ∞ b := contDiff_const
    have hκU : ContDiff ℝ ∞ (κ • U) := hU.const_smul κ
    change gradS (b+κ • U) x = _
    rw [Moving.gradS_add hb hκU,Pi.add_apply,Geometry.gradS_const_smul κ U x]
    simp [b,u,gradS,gradient]
  have hD₁ : D x = a x*M+κ*V x*I := by
    change ⟪A x (gradS (a*V) x),u⟫_ℝ = _
    rw [gradS_product_apply ha hV x,hGrad,map_add,map_smul,map_smul,map_smul,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
    unfold M I v
    ring
  change -2*D x ≤ -κ*J x + (4/κ)*R x
  rw [hD₁]
  have hCross := positivePerturbation_energy_cross κ (V x) (a x) I E M hκ (hVpos x hx)
    ⟨ha₀,ha₁⟩ hI hE hMix hZero
  exact hCross.trans_eq (by dsimp only [I,E,J,R,u,v]; ring)

end YauGap.Recovery
