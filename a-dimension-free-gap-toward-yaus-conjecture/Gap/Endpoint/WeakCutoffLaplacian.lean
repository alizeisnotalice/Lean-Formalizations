module

public import Gap.Endpoint.WeakCutoffProduct
public import Gap.Angular.WeakOuterHOne
public import Gap.Angular.WeakCaccioppoli
public import Gap.Endpoint.CutoffLaplacian

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem composedWeakLaplacian_integrable (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    Integrable (roundComposedWeakLaplacian u φ) (round n) := by
  let μ := round n
  let V := roundH2Value u
  let D := roundH2D n u
  let G := roundH2Gradient u
  have hφ' : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B,_,hB⟩ := exists_abs_bound_of_compact_support hφ'.continuous hφC.deriv
  obtain ⟨C,_,hC⟩ := exists_abs_bound_of_compact_support hφ'.continuous_deriv_one hφC.deriv.deriv
  have hD : Integrable D μ := (Lp.memLp D).integrable (by norm_num)
  have hG : Integrable (fun x => ‖G x‖^2) μ :=
    (Lp.memLp G).integrable_norm_pow (p := 2) (by norm_num)
  have h₁ := hD.bdd_mul (hφ'.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V))
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB (V x)))
  have h₂ := hG.bdd_mul
    (hφ'.continuous_deriv_one.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V))
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC (V x)))
  exact h₁.sub h₂

/-- The physical weak Laplacian of a bounded C² profile in the round
H² graph. This uses actual signs and only L¹ integrability. -/
theorem weak_round_profile_laplacian (hn : 0 < n) (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    (g' : Amb n → ℝ) (hg' : ContDiff ℝ ∞ g') :
    (∫ x, φ (roundH2Value u x)*lapS g' x ∂round n) =
      ∫ x, (-roundComposedWeakLaplacian u φ x)*g' x ∂round n := by
  let μ := round n
  let U := roundH2Value u
  let D := roundH2D n u
  let G := roundH2Gradient u
  let w x := φ (U x)
  let Δw := -roundComposedWeakLaplacian u φ
  have hChain := weak_round_chain_C2 hn u hg' hφ hφC
  change (∫ x, w x*(-lapS g' x) ∂μ) =
    (∫ x, deriv φ (U x)*D x*g' x ∂μ)-
    ∫ x, deriv (deriv φ) (U x)*‖G x‖^2*g' x ∂μ at hChain
  have hφ' : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨B,_,hB⟩ := exists_abs_bound_of_compact_support hφ'.continuous hφC.deriv
  obtain ⟨C,_,hC⟩ := exists_abs_bound_of_compact_support hφ'.continuous_deriv_one hφC.deriv.deriv
  obtain ⟨M,hM⟩ := norm_ae_bounded_round (round_support n) hg'.continuous.continuousOn
  have hI₁ : Integrable (fun x => deriv φ (U x)*D x*g' x) μ :=
    (((Lp.memLp D).integrable (by norm_num)).bdd_mul
      (hφ'.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB (U x)))).mul_bdd
      hg'.continuous.aestronglyMeasurable hM
  have hI₂ : Integrable (fun x => deriv (deriv φ) (U x)*‖G x‖^2*g' x) μ :=
    (((Lp.memLp G).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hφ'.continuous_deriv_one.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC (U x)))).mul_bdd
      hg'.continuous.aestronglyMeasurable hM
  rw [← integral_sub hI₁ hI₂] at hChain
  have heq := congrArg Neg.neg hChain
  simp only [mul_neg,integral_neg,neg_neg] at heq
  refine heq.trans ?_
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [Δw,Pi.neg_apply,roundComposedWeakLaplacian,G,D,U]
    ring

/-- (10.11)'s full weak Laplacian product identity for a scalar profile of
a true round H² obstacle. The gradient and both Laplacians are those of
the physical sphere, even though the profile need only have an L¹
Laplacian. -/
theorem weak_round_squared_cutoff_laplacian (hn : 0 < n) (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    {ζ g : Amb n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hg : ContDiff ℝ ∞ g) :
    let z x := φ (roundH2Value u x)
    let dz x := deriv φ (roundH2Value u x) • roundH2Gradient u x
    let Δz x := -roundComposedWeakLaplacian u φ x
    (∫ x, ((ζ x)^2*(z x)^2)*lapS g x ∂round n) =
      ∫ x, (2*(ζ x)^2*z x*Δz x+2*(ζ x)^2*‖dz x‖^2+
        2*ζ x*(z x)^2*lapS ζ x+2*(z x)^2*‖gradS ζ x‖^2+
        8*ζ x*z x*⟪gradS ζ x,dz x⟫_ℝ)*g x ∂round n := by
  let μ := round n
  let U := roundH2Value u
  let D := roundH2D n u
  let G := roundH2Gradient u
  let z x := φ (U x)
  let dz x := deriv φ (U x) • G x
  let Δz x := -roundComposedWeakLaplacian u φ x
  let Φ x := (φ x)^2
  let w x := Φ (U x)
  let dw x := deriv Φ (U x) • G x
  let Δw := -roundComposedWeakLaplacian u Φ
  let p := ζ*ζ
  have hΦ : ContDiff ℝ 2 Φ := hφ.pow 2
  have hΦC : HasCompactSupport Φ := by
    rw [show Φ = φ*φ from funext fun x => pow_two (φ x)]
    exact hφC.mul_right
  have hVol : VolumeHOne w dw := roundVolumeHOne_capped_comp u hΦ hΦC
  have hΔw : Integrable Δw μ := (composedWeakLaplacian_integrable u hΦ hΦC).neg
  have hWeak := weak_round_profile_laplacian hn u hΦ hΦC
  have hdw (v : ℝ) : deriv Φ v = 2*φ v*deriv φ v := by
    have hh := ((hφ.differentiable (by norm_num) v).hasDerivAt).pow 2
    change HasDerivAt Φ _ v at hh
    simpa only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] using hh.deriv
  have hΔ (v : ℝ) : deriv (deriv Φ) v = 2*(deriv φ v)^2+2*φ v*deriv (deriv φ) v := by
    have hφd := (show ContDiff ℝ (1+1) φ from hφ).deriv'
    rw [show deriv Φ = (2:ℝ) • (φ*deriv φ) by funext t; simp [hdw t,mul_assoc]]
    rw [deriv_const_smul 2 ((hφ.differentiable (by norm_num) v).mul
      (hφd.differentiable (by norm_num) v)),
      deriv_mul (hφ.differentiable (by norm_num) v) (hφd.differentiable (by norm_num) v)]
    simp only [smul_eq_mul]
    ring
  have hΔwp (x : Amb n) : Δw x = 2*z x*Δz x+2*‖dz x‖^2 := by
    simp only [Δw,Δz,z,dz,roundComposedWeakLaplacian,Pi.neg_apply,hdw,hΔ,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,U,G]
    ring
  have hdwp (x : Amb n) : dw x = (2*z x) • dz x := by
    simp only [dw,dz,z,hdw,smul_smul]
  have hprod := volume_round_laplacian_mul_smooth hn hVol hΔw hWeak (hζ.mul hζ) hg
  change (∫ x, ((ζ x)^2*(z x)^2)*lapS g x ∂μ) = _
  have hLeft : (∫ x, ((ζ x)^2*(z x)^2)*lapS g x ∂μ) = ∫ x, (p x*w x)*lapS g x ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by simp only [p,Pi.mul_apply,w,Φ,z,pow_two])
  rw [hLeft]
  refine hprod.trans ?_
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  change (ζ x*ζ x*Δw x+w x*lapS (ζ*ζ) x+2*⟪dw x,gradS (ζ*ζ) x⟫_ℝ)*g x =
    (2*(ζ x)^2*z x*Δz x+2*(ζ x)^2*‖dz x‖^2+
      2*ζ x*(z x)^2*lapS ζ x+2*(z x)^2*‖gradS ζ x‖^2+
      8*ζ x*z x*⟪gradS ζ x,dz x⟫_ℝ)*g x
  rw [hΔwp,hdwp,round_laplacian_product hn hζ hζ hx,round_gradient_product hζ hζ,
    real_inner_self_eq_norm_sq]
  simp only [w,Φ,z,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    real_inner_comm (dz x) (gradS ζ x)]
  ring

end YauGap.Endpoint
