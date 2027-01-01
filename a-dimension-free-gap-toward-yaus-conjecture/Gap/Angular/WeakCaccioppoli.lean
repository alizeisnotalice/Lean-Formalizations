module

public import Gap.Angular.RoundFirstWeakChain

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

variable {n : ℕ}

/-- True nonlinear value, differential and weak positive Laplacian from a
member of the common physical volume-H² graph. -/
noncomputable def roundComposedWeakLaplacian (u : RoundDomain n) (φ : ℝ → ℝ) :
    Amb n → ℝ := fun x ↦ deriv φ (roundH2Value u x)*roundH2D n u x -
      deriv (deriv φ) (roundH2Value u x)*‖roundH2Gradient u x‖^2

theorem round_weak_caccioppoli (hn : 0 < n) (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let W x := φ (roundH2Value u x)
    let dW x := deriv φ (roundH2Value u x) • roundH2Gradient u x
    let P := roundComposedWeakLaplacian u φ
    (∫ x, (η x)^2*‖dW x‖^2 ∂round n) ≤
      2*(∫ x, P x*W x*(η x)^2 ∂round n) +
        4*(∫ x, (W x)^2*‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let U := roundH2Value u
  let G := roundH2Gradient u
  let D := roundH2D n u
  let W x := φ (U x)
  let dW x := deriv φ (U x) • G x
  let P := roundComposedWeakLaplacian u φ
  let Φ (v : ℝ) := (φ v)^2/2
  let f := η*η
  have hf : ContDiff ℝ ∞ f := hη.mul hη
  have hΦ : ContDiff ℝ 2 Φ := (hφ.pow 2).div_const _
  have hSupSquare {f : ℝ → ℝ} (hf : HasCompactSupport f) :
      HasCompactSupport (fun a ↦ (f a)^2) := by
    simp only [pow_two]
    exact hf.mul_right
  have hΦC : HasCompactSupport Φ := by
    rw [hasCompactSupport_iff_eventuallyEq] at hφC ⊢
    exact hφC.mono fun a ha ↦ by
      change (φ a)^2/2 = 0
      rw [show φ a = 0 from ha]
      norm_num
  have hφd := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  have hd₀ (x : ℝ) : deriv Φ x = φ x*deriv φ x := by
    have he := (((hφ.differentiable (by norm_num) x).hasDerivAt).pow 2).div_const 2
    change HasDerivAt Φ _ x at he
    rw [he.deriv]
    simp only [Nat.cast_ofNat]
    ring
  have hd₁ (x : ℝ) : deriv (deriv Φ) x = (deriv φ x)^2+φ x*deriv (deriv φ) x := by
    rw [show deriv Φ = fun x ↦ φ x*deriv φ x from funext hd₀]
    change deriv (φ*deriv φ) x = _
    rw [deriv_mul (hφ.differentiable (by norm_num) x) (hφd.differentiable (by norm_num) x)]
    ring
  have hGrad (x : Amb n) : gradS f x = (2*η x) • gradS η x := by
    change gradS (η*η) x = _
    rw [gradS_product_apply hη hη,← add_smul]
    ring_nf
  let F₀ x := Φ (U x)*(-lapS f x)
  let K x := W x*η x*⟪dW x,gradS η x⟫_ℝ
  let J x := (η x)^2*‖dW x‖^2
  let E x := (W x)^2*‖gradS η x‖^2
  let R x := P x*W x*(η x)^2
  have hL (x : Amb n) : deriv Φ (U x)*⟪G x,gradS f x⟫_ℝ = 2*K x := by
    rw [hd₀,hGrad]
    simp only [K,W,dW,real_inner_smul_left,real_inner_smul_right]
    ring
  have hRight (x : Amb n) : deriv Φ (U x)*D x*f x -
      deriv (deriv Φ) (U x)*‖G x‖^2*f x = R x-J x := by
    rw [hd₀,hd₁]
    simp only [R,J,P,W,dW,roundComposedWeakLaplacian,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      f,Pi.mul_apply,U,D,G]
    ring
  let hVol := isotropic_round_stress hn
  have hI (p : Amb n → ℝ) (hp : Continuous p) {κ : ℝ → ℝ} (hκ : Continuous κ)
      (hκC : HasCompactSupport κ) {Z : Amb n → ℝ} (hZ : Integrable Z μ) :
      Integrable (fun x ↦ κ (U x)*Z x*p x) μ := by
    obtain ⟨B,_,hB⟩ := exists_abs_bound_of_compact_support hκ hκC
    obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hp.continuousOn
    exact (hZ.bdd_mul (hκ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
      (Eventually.of_forall (fun x ↦ show ‖κ (U x)‖ ≤ B from hB _))).mul_bdd
        hp.aestronglyMeasurable hC
  have hD : Integrable D μ := (Lp.memLp D).integrable (by norm_num)
  have hG : Integrable (fun x ↦ ‖G x‖^2) μ :=
    (Lp.memLp G).integrable_norm_pow (by norm_num)
  have hΦd : ContDiff ℝ 1 (deriv Φ) := (show ContDiff ℝ (1+1) Φ from hΦ).deriv'
  have hI₀ := hI f hf.continuous (κ := deriv Φ) hΦd.continuous hΦC.deriv hD
  have hI₁ := hI f hf.continuous (κ := deriv (deriv Φ)) hΦd.continuous_deriv_one hΦC.deriv.deriv hG
  have hJ : Integrable J μ := by
    apply (hI (fun x ↦ (η x)^2) (hη.continuous.pow 2)
      (κ := fun a ↦ (deriv φ a)^2) ((hφd.continuous).pow 2) (hSupSquare hφC.deriv) hG).congr
    exact ae_of_all _ fun x ↦ by
      simp only [J,dW,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
  have hE : Integrable E μ := by
    have hB := hI (fun x ↦ (1:ℝ)) continuous_const (κ := fun a ↦ (φ a)^2)
      (hφ.continuous.pow 2) (hSupSquare hφC) (Z := fun x ↦ ‖gradS η x‖^2)
      (hVol.integrable ((contDiff_gradS hη).continuous.norm.pow 2))
    simpa only [E,W,mul_one] using hB
  have hR : Integrable R μ := by
    apply ((hI₀.sub hI₁).add hJ).congr
    exact ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply,Pi.sub_apply,hRight,sub_add_cancel]
  have hK : Integrable K μ := by
    let v := (memLp_roundSupport (round_support n) (contDiff_gradS hη).continuous).toLp (gradS η)
    have hv : v =ᵐ[μ] gradS η := MemLp.coeFn_toLp _
    have he : Integrable (fun x ↦ ⟪G x,gradS η x⟫_ℝ) μ :=
      (L2.integrable_inner (𝕜 := ℝ) G v).congr (hv.mono fun x hx ↦ by
        change ⟪G x,v x⟫_ℝ = ⟪G x,gradS η x⟫_ℝ
        rw [hx])
    apply (hI η hη.continuous (κ := φ*deriv φ)
      (hφ.continuous.mul hφd.continuous) (hφC.mul_right) he).congr
    exact ae_of_all _ fun x ↦ by
      simp only [K,Pi.mul_apply,W,dW,real_inner_smul_left]
      ring
  have h₁ := round_weak_first_chain hn u hf hΦ hΦC
  have h₂ := weak_round_chain_C2 hn u hf hΦ hΦC
  change (∫ x,F₀ x ∂μ) = ∫ x, deriv Φ (U x)*⟪G x,gradS f x⟫_ℝ ∂μ at h₁
  change (∫ x,F₀ x ∂μ) = (∫ x,deriv Φ (U x)*D x*f x ∂μ) -
    (∫ x,deriv (deriv Φ) (U x)*‖G x‖^2*f x ∂μ) at h₂
  rw [show (fun x ↦ deriv Φ (U x)*⟪G x,gradS f x⟫_ℝ) = (fun x ↦ 2*K x) from funext hL,
    integral_const_mul] at h₁
  rw [← integral_sub hI₀ hI₁,show (fun x ↦ deriv Φ (U x)*D x*f x -
    deriv (deriv Φ) (U x)*‖G x‖^2*f x) = (fun x ↦ R x-J x) from funext hRight,
    integral_sub hR hJ] at h₂
  have hpoint (x : Amb n) : 0 ≤ J x+4*K x+4*E x := by
    have he := sq_nonneg ‖η x • dW x + (2*W x) • gradS η x‖
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right] at he
    simp only [J,K,E]
    linarith only [he]
  have hN : 0 ≤ ∫ x, J x+4*K x+4*E x ∂μ := integral_nonneg hpoint
  change 0 ≤ ∫ x, (J + fun y ↦ 4*K y) x + 4*E x ∂μ at hN
  rw [integral_add (hJ.add (hK.const_mul 4)) (hE.const_mul 4)] at hN
  change 0 ≤ (∫ x, J x+4*K x ∂μ) + ∫ x,4*E x ∂μ at hN
  rw [integral_add hJ (hK.const_mul 4),integral_const_mul,integral_const_mul] at hN
  change (∫ x,J x ∂μ) ≤ 2*(∫ x,R x ∂μ)+4*(∫ x,E x ∂μ)
  linarith only [h₁,h₂,hN]

end YauGap.Geometry
