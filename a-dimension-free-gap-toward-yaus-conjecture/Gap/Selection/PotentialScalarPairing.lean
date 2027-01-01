module

public import Gap.Selection.PotentialCompensation
public import Gap.Endpoint.CutoffLaplacian

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def potentialEnergyDensity (A : Amb n → End n) (a : Amb n → ℝ) (x : Amb n) : ℝ :=
  ⟪A x (gradS a x),gradS a x⟫_ℝ

theorem potentialEnergyDensity_continuous (hPair : SmoothPair ρ A)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) : Continuous (potentialEnergyDensity A a) :=
  (hPair.2.1.continuous.clm_apply (contDiff_gradS ha).continuous).inner (contDiff_gradS ha).continuous

theorem potentialEnergyDensity_integral (hPair : SmoothPair ρ A)
    (a : Amb n → ℝ) :
    (∫ x, potentialEnergyDensity A a x ∂weighted ρ) = energy (weighted ρ) A a := by
  apply integral_congr_ae
  filter_upwards [hPair.2.2.1.2.1] with x hx
  have hA := (hPair.2.2.2 x hx).2.1
  unfold potentialEnergyDensity gradS
  have hAProj := DFunLike.congr_fun (comp_proj_of_annihilates hA.1) (gradient a x)
  have hProjA := DFunLike.congr_fun (proj_comp_of_admissible hA) (gradient a x)
  change A x (proj x (gradient a x)) = A x (gradient a x) at hAProj
  change proj x (A x (gradient a x)) = A x (gradient a x) at hProjA
  rw [hAProj,← proj_inner_swap,hProjA]

theorem potential_scalar_round_green (hn : 0 < n) (hPair : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {a b φ : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hφ : ContDiff ℝ ∞ φ) (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    (hb : ContDiff ℝ ∞ b) :
    let v := Real.sqrt s • a
    (∫ x, φ x*‖gradS v x‖^2 ∂round n) + (∫ x, v x*⟪gradS v x,gradS φ x⟫_ℝ ∂round n) =
      ∫ x, φ x*a x*b x ∂weighted ρ := by
  let v := Real.sqrt s • a
  let p := gradS v
  have hv : ContDiff ℝ ∞ v := ha.const_smul (Real.sqrt s)
  have hP := contDiff_gradS hv
  have hR := round_green hn hv (hv.mul hφ)
  have h₁ : Integrable (fun x => φ x*‖p x‖^2) (round n) :=
    (Smoothing.round_param n).integrable (hφ.continuous.mul (hP.continuous.norm.pow 2))
  have h₂ : Integrable (fun x => v x*⟪p x,gradS φ x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable (hv.continuous.mul
      (hP.continuous.inner (contDiff_gradS hφ).continuous))
  have hL : (fun x => ⟪p x,gradS (v*φ) x⟫_ℝ) =ᵐ[round n]
      fun x => (φ x*‖p x‖^2)+(v x*⟪p x,gradS φ x⟫_ℝ) := by
    apply ae_of_all
    intro x
    rw [round_gradient_product hv hφ]
    change ⟪p x,v x • gradS φ x + φ x • p x⟫_ℝ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  change (∫ x, ⟪p x,gradS (v*φ) x⟫_ℝ ∂round n) =
    -(∫ x, v x*φ x*lapS v x ∂round n) at hR
  rw [integral_congr_ae hL,integral_add h₁ h₂] at hR
  change (∫ x, φ x*‖p x‖^2 ∂round n) + (∫ x, v x*⟪p x,gradS φ x⟫_ℝ ∂round n) = _
  rw [hR,← integral_neg,weighted_integral_eq_mul hPair]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hS : lapS v x = Real.sqrt s * lapS a x := by
    change LinearMap.trace ℝ (Amb n) (hessS v x).toLinearMap =
      Real.sqrt s*LinearMap.trace ℝ (Amb n) (hessS a x).toLinearMap
    rw [show hessS v x = Real.sqrt s • hessS a x from congrFun (hessS_smul (Real.sqrt s) ha) x]
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
  change -(v x*φ x*lapS v x) = ρ x*(φ x*a x*b x)
  rw [hS]
  change -(Real.sqrt s*a x*φ x*(Real.sqrt s*lapS a x)) = _
  have he := potential_charge_of_chain hPair hab hx
  nlinarith only [congrArg (fun r => r*(φ x*a x)) he,
    congrArg (fun r => r*(φ x*a x*lapS a x)) (Real.sq_sqrt hs.le)]

theorem potential_scalar_mixed_pairing (hPair : SmoothPair ρ A)
    {a φ : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (ha₀ : (∫ x, a x ∂weighted ρ) = 0) :
    mixedEnergy (weighted ρ) A a (a*φ) - stressCovariance (weighted ρ) a (a*φ)/2 =
      (∫ x, φ x*potentialEnergyDensity A a x ∂weighted ρ) -
        (1/2)*(∫ x, φ x*a x^2 ∂weighted ρ) +
      (∫ x, a x*⟪A x (gradS a x),gradS φ x⟫_ℝ ∂weighted ρ) := by
  let τ := weighted ρ
  let m := ∫ x, (a*φ) x ∂τ
  have hA := hPair.2.2.1
  have hQ : stressCovariance τ a (a*φ) = ∫ x, φ x*a x^2 ∂τ := by
    unfold stressCovariance
    rw [ha₀]
    simp only [sub_zero,Pi.mul_apply,mul_sub]
    have h1 : Integrable (fun x => a x*(a x*φ x)) τ :=
      hA.integrable (ha.continuous.mul (ha.continuous.mul hφ.continuous))
    change (∫ x, a x*(a x*φ x)-a x*m ∂τ) = _
    rw [integral_sub h1 ((hA.integrable ha.continuous).mul_const m), integral_mul_const,ha₀,zero_mul,sub_zero]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hZ : mixedEnergy τ A a (a*φ) =
      (∫ x, φ x*potentialEnergyDensity A a x ∂τ) +
      (∫ x, a x*⟪A x (gradS a x),gradS φ x⟫_ℝ ∂τ) := by
    have h1 : Integrable (fun x => φ x*potentialEnergyDensity A a x) τ :=
      hA.integrable (hφ.continuous.mul (potentialEnergyDensity_continuous hPair ha))
    have h2 : Integrable (fun x => a x*⟪A x (gradS a x),gradS φ x⟫_ℝ) τ :=
      hA.integrable (ha.continuous.mul ((hPair.2.1.continuous.clm_apply
        (contDiff_gradS ha).continuous).inner (contDiff_gradS hφ).continuous))
    rw [← integral_add h1 h2]
    unfold mixedEnergy
    apply integral_congr_ae
    filter_upwards [hA.2.1] with x hx
    have hAx := (hPair.2.2.2 x hx).2.1
    have hPA := DFunLike.congr_fun (proj_comp_of_admissible hAx) (gradient a x)
    have hAP := DFunLike.congr_fun (comp_proj_of_annihilates hAx.1) (gradient a x)
    change proj x (A x (gradient a x)) = A x (gradient a x) at hPA
    change A x (gradS a x) = A x (gradient a x) at hAP
    have hPairing : ⟪A x (gradient a x),gradient (a*φ) x⟫_ℝ =
        ⟪A x (gradS a x),gradS (a*φ) x⟫_ℝ := by
      rw [hAP,gradS,← proj_inner_swap,hPA]
    rw [hPairing,round_gradient_product ha hφ]
    change ⟪A x (gradS a x),a x • gradS φ x + φ x • gradS a x⟫_ℝ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold potentialEnergyDensity
    ring
  rw [hZ,hQ]
  ring

/-- Exact decomposition of the scalar error in (4.4), before the three
small terms are passed to the limit. -/
theorem potential_scalar_pair_exact (hn : 0 < n) (hPair : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {a b φ : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hφ : ContDiff ℝ ∞ φ) (ha₀ : (∫ x, a x ∂weighted ρ) = 0)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    let v := Real.sqrt s • a
    (∫ x, φ x*potentialEnergyDensity A a x ∂weighted ρ) -
      (∫ x, φ x*‖gradS v x‖^2 ∂round n) + (1/2)*(∫ x, φ x*a x^2 ∂weighted ρ) =
      (mixedEnergy (weighted ρ) A a (a*φ) - stressCovariance (weighted ρ) a (a*φ)/2) -
        ((∫ x, a x*⟪A x (gradS a x),gradS φ x⟫_ℝ ∂weighted ρ) -
          (∫ x, v x*⟪gradS v x,gradS φ x⟫_ℝ ∂round n)) +
        ∫ x, φ x*a x*(a x-b x) ∂weighted ρ := by
  have hE := potential_scalar_mixed_pairing hPair ha hφ ha₀
  have hG := potential_scalar_round_green hn hPair hs ha hφ hab hb
  dsimp only at hG ⊢
  have hA := hPair.2.2.1
  have hErr : (∫ x, φ x*a x*(a x-b x) ∂weighted ρ) =
      (∫ x, φ x*a x^2 ∂weighted ρ) - ∫ x, φ x*a x*b x ∂weighted ρ := by
    have h1 : Integrable (fun x => φ x*a x^2) (weighted ρ) :=
      hA.integrable (hφ.continuous.mul (ha.continuous.pow 2))
    have h2 : Integrable (fun x => φ x*a x*b x) (weighted ρ) :=
      hA.integrable ((hφ.continuous.mul ha.continuous).mul hb.continuous)
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  linarith only [hE,hG,hErr]

end YauGap.Selection
