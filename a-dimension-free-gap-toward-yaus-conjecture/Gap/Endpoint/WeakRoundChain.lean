module

public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Moving.WeakQuartic
public import Gap.Selection.UniformPotentialBounds

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Geometry Moving Selection InnerProductSpace
open scoped InnerProductSpace Topology ContDiff

variable {n : ℕ}

theorem isotropic_round_smoothPair (hn : 0 < n) :
    SmoothPair (fun _ : Amb n => (1 : ℝ)) (isotropicStress (n := n)) := by
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hθ : 0 < θ := div_pos (by positivity) (by positivity)
  refine ⟨contDiff_const,Geometry.contDiff_proj.const_smul θ,?_,?_⟩
  · rw [weighted_one_eq_round]
    exact isotropic_round_stress hn
  · intro x hx
    refine ⟨zero_lt_one,isotropicStress_admissible hn hx,?_⟩
    intro u hu hne
    change 0 < ⟪θ • proj x u,u⟫_ℝ
    have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm u x).trans hu
    simp only [proj_apply, hu', zero_smul, smul_zero, sub_zero,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hθ (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Every gradient in the physical closed round graph is a.e. tangential. -/
theorem roundH2Gradient_proj_ae (hn : 0 < n) (u : RoundDomain n) :
    ∀ᵐ x ∂round n, proj x (roundH2Gradient u x) = roundH2Gradient u x := by
  let P := roundContinuousFiber (proj (n := n)) continuous_proj
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  let K : Set (RoundDomain n) := {v | P (G v) = G v}
  have hk : IsClosed K := isClosed_eq (P.continuous.comp G.continuous) G.continuous
  have hP : u ∈ K := by
    apply closure_minimal _ hk (smoothRoundH2_denseRange (round_support n) u)
    rintro _ ⟨f,rfl⟩
    have hf := Limit.SmoothSphereTests.smooth f
    let z := smoothRoundH2 (round n) (round_support n) f.val hf
    have hG : roundH2Gradient z =ᵐ[round n] gradS f.val :=
      (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp
    change P (G z) = G z
    apply Lp.ext
    filter_upwards [roundContinuousFiber_ae (proj (n := n)) continuous_proj (G z), hG, round_support n]
      with x hp hg hx
    rw [hp,show G z x = gradS f.val x from hg]
    exact proj_idempotent hn hx _
  have he : P (G u) = G u := hP
  filter_upwards [roundContinuousFiber_ae (proj (n := n)) continuous_proj (G u)] with x hx
  exact hx.symm.trans (congrArg (fun f : Lp (Amb n) 2 (round n) => f x) he)

/-- The graph operator for the isotropic stress is the same round
Laplacian times the explicit scalar (n/(n+1)). -/
theorem roundH2L_isotropic_eq_laplacian (hn : 0 < n) (p : RoundDensityBounds (fun _ : Amb n => 1))
    (u : RoundDomain n) :
    (weightedH2L p isotropicStress (isotropic_round_smoothPair hn).2.1.continuous) u =
      p.volumeToWeighted (((n : ℝ)/(n+1)) • roundH2D n u) := by
  let h := isotropic_round_smoothPair hn
  let θ : ℝ := (n : ℝ)/((n : ℝ)+1)
  let L := weightedH2L p isotropicStress h.2.1.continuous
  let D := roundH2D n
  let K : Set (RoundDomain n) := {v | L v = p.volumeToWeighted (θ • D v)}
  have hK : IsClosed K := isClosed_eq L.continuous
    (p.volumeToWeighted.continuous.comp (D.continuous.const_smul θ))
  change u ∈ K
  apply closure_minimal _ hK (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f,rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  have hR : (θ • D z : Lp ℝ 2 (round n)) =ᵐ[round n] fun x => θ * (-lapS f.val x) := by
    filter_upwards [Lp.coeFn_smul θ (D z), roundH2D_smooth_ae hf] with x hx hy
    rw [hx,Pi.smul_apply,smul_eq_mul,show D z x = _ from hy]
  have hR' : (θ • D z : Lp ℝ 2 (round n)) =ᵐ[weighted (fun _ : Amb n => 1)]
      fun x => θ * (-lapS f.val x) := by rwa [weighted_one_eq_round]
  change L z = _
  apply Lp.ext
  filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf, p.volumeToWeighted_ae (θ • D z),
    hR', h.2.2.1.2.1] with x hl hv hd hx
  rw [hl,hv,hd,isotropic_Lop hn hx]
  change -(θ * lapS f.val x) = θ * -lapS f.val x
  ring

/-- Distributional round chain rule for bounded C² profiles of a genuine
weak jet. Both the gradient square and its weak Laplacian are physical
volume quantities. -/
theorem weak_round_chain_C2 (hn : 0 < n) (u : RoundDomain n)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    let U := roundH2Value u
    let G := roundH2Gradient u
    let D := roundH2D n u
    (∫ x, φ (U x) * (-lapS g x) ∂round n) =
      (∫ x, deriv φ (U x) * D x * g x ∂round n) -
      (∫ x, deriv (deriv φ) (U x) * ‖G x‖^2 * g x ∂round n) := by
  let h := isotropic_round_smoothPair hn
  let one : Amb n → ℝ := fun _ => 1
  let μ := weighted one
  have hμ : μ = round n := weighted_one_eq_round n
  let p := Classical.choice (exists_roundDensityBounds (ρ := one) continuous_const
    (fun _ _ => zero_lt_one))
  let θ : ℝ := (n : ℝ)/((n : ℝ)+1)
  have hθ : 0 < θ := by positivity
  let U := roundH2Value u
  let G := roundH2Gradient u
  let D := roundH2D n u
  let V := weightedH2Value p u
  let L := weightedH2L p isotropicStress h.2.1.continuous u
  have hAC : round n ≪ μ := by rw [hμ]
  have hV : V =ᵐ[round n] U := hAC (p.volumeToWeighted_ae U)
  have hL : L =ᵐ[round n] fun x => θ * D x := by
    have hEq := roundH2L_isotropic_eq_laplacian hn p u
    change L = p.volumeToWeighted (θ • D) at hEq
    have hp' : p.volumeToWeighted (θ • D) =ᵐ[round n] (θ • D : Lp ℝ 2 (round n)) :=
      hAC (p.volumeToWeighted_ae _)
    rw [hEq]
    exact hp'.trans ((Lp.coeFn_smul θ D).mono fun x hx => by
      rw [hx,Pi.smul_apply,smul_eq_mul])
  have hGrad : ∀ᵐ x ∂round n, ⟪isotropicStress x (G x), G x⟫_ℝ = θ * ‖G x‖^2 := by
    filter_upwards [roundH2Gradient_proj_ae hn u] with x hx
    change ⟪θ • proj x (G x),G x⟫_ℝ = _
    rw [hx,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hchain := weak_stress_chain_C2_outer hn p h u hg hφ hφC
  change (∫ x, φ (V x) * Lop isotropicStress g x ∂μ) =
    (∫ x, deriv φ (V x) * L x * g x ∂μ) -
    (∫ x, deriv (deriv φ) (V x) * ⟪isotropicStress x (G x), G x⟫_ℝ * g x ∂μ) at hchain
  rw [hμ] at hchain
  have h₁ : (∫ x, φ (V x) * Lop isotropicStress g x ∂round n) =
      θ * ∫ x, φ (U x) * (-lapS g x) ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hV,round_support n] with x hx hr
    rw [hx,isotropic_Lop hn hr]
    change _ * -(θ * lapS g x) = _
    ring
  have h₂ : (∫ x, deriv φ (V x) * L x * g x ∂round n) =
      θ * ∫ x, deriv φ (U x) * D x * g x ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hV,hL] with x hx hy
    rw [hx,hy]
    ring
  have h₃ : (∫ x, deriv (deriv φ) (V x) * ⟪isotropicStress x (G x),G x⟫_ℝ * g x ∂round n) =
      θ * ∫ x, deriv (deriv φ) (U x) * ‖G x‖^2 * g x ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hV,hGrad] with x hx hy
    rw [hx,hy]
    ring
  rw [h₁,h₂,h₃,← mul_sub] at hchain
  exact mul_left_cancel₀ hθ.ne' hchain

end YauGap.Endpoint
