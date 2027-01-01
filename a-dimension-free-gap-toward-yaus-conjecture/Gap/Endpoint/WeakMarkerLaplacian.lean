module

public import Gap.Endpoint.WeakRoundChain
public import Gap.Endpoint.WeakHeatPrimitiveBound
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Geometry Moving Selection InnerProductSpace
open scoped InnerProductSpace Topology ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem exists_square_profile : ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
    ∀ x, |x| ≤ 1 → φ x = x^2/2 ∧ deriv φ x = x ∧ deriv (deriv φ) x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let q := fun x : ℝ => x ^ 2 / 2
  let φ := fun x : ℝ => b x * q x
  have hφ : ContDiff ℝ 2 φ := b.contDiff.mul ((contDiff_id.pow 2).div_const 2)
  have hc : HasCompactSupport φ := b.hasCompactSupport.mul_right
  refine ⟨φ,hφ,hc,fun x hx => ?_⟩
  have hN : φ =ᶠ[𝓝 x] q := by
    have hx' : |x| < 2 := hx.trans_lt (by norm_num)
    filter_upwards [(continuous_abs.continuousAt (x := x)).eventually (Iio_mem_nhds hx')] with y hy
    have hb := b.one_of_mem_closedBall (show y ∈ Metric.closedBall 0 b.rIn by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hy.le)
    simp [φ,hb]
  have hd : deriv q = fun y => y := by
    funext y
    have hd := ((hasDerivAt_id y).pow 2).div_const (2 : ℝ)
    simpa only [q, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_comm (2 : ℝ),
      mul_div_cancel_right₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hd.deriv
  have hd₂ : deriv (deriv q) x = 1 := by rw [hd]; exact (hasDerivAt_id x).deriv
  exact ⟨hN.eq_of_nhds, hN.deriv_eq.trans (congrFun hd x), hN.deriv.deriv_eq.trans hd₂⟩

/-- Exact distributional formula for the square of any bounded physical
weak graph jet. In particular, no pointwise second derivative of the
square of the obstacle is assumed. -/
theorem weak_round_square_laplacian (hn : 0 < n) (u : RoundDomain n)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ 1)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    let U := roundH2Value u
    let G := roundH2Gradient u
    let D := roundH2D n u
    (∫ x, (U x^2/2) * lapS g x ∂round n) =
      (∫ x, (-(U x*D x) + ‖G x‖^2) * g x ∂round n) := by
  let U := roundH2Value u
  let G := roundH2Gradient u
  let D := roundH2D n u
  obtain ⟨φ,hφ,hc,hφeq⟩ := exists_square_profile
  have hChain := weak_round_chain_C2 hn u hg hφ hc
  have h₁ : (∫ x, φ (U x) * -lapS g x ∂round n) =
      -(∫ x, (U x^2/2) * lapS g x ∂round n) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    change φ (U x) * -lapS g x = -(U x^2/2*lapS g x)
    rw [(hφeq (U x) hx).1,mul_neg]
  have h₂ : (∫ x, deriv φ (U x) * D x * g x ∂round n) =
      ∫ x, U x * D x * g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [(hφeq (U x) hx).2.1]
  have h₃ : (∫ x, deriv (deriv φ) (U x) * ‖G x‖^2 * g x ∂round n) =
      ∫ x, ‖G x‖^2 * g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [(hφeq (U x) hx).2.2,one_mul]
  dsimp only at hChain
  change (∫ x, φ (U x) * (-lapS g x) ∂round n) =
    (∫ x, deriv φ (U x) * D x * g x ∂round n) -
      (∫ x, deriv (deriv φ) (U x) * ‖G x‖^2 * g x ∂round n) at hChain
  rw [h₁,h₂,h₃] at hChain
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hg.continuous.continuousOn
  have hUG : Integrable (fun x => U x * D x * g x) (round n) := by
    have hUD : Integrable (fun x => U x * D x) (round n) := by
      have hi := L2.integrable_inner (𝕜 := ℝ) D U
      exact hi
    exact hUD.mul_bdd hg.continuous.aestronglyMeasurable hC
  have hGD : Integrable (fun x => ‖G x‖ ^ 2 * g x) (round n) := by
    have hi := (L2.integrable_inner (𝕜 := ℝ) G G).congr
      (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (G x))
    exact hi.mul_bdd hg.continuous.aestronglyMeasurable hC
  have hSum :
      (∫ x, (-(U x * D x)+‖G x‖^2)*g x ∂round n) =
        -(∫ x, U x*D x*g x ∂round n) + ∫ x, ‖G x‖^2*g x ∂round n := by
    simp_rw [add_mul,neg_mul]
    change (∫ x, (-fun x => U x * D x * g x) x + ‖G x‖^2*g x ∂round n) = _
    rw [integral_add hUG.neg hGD]
    change (∫ x, -(U x * D x * g x) ∂round n) + (∫ x, ‖G x‖^2*g x ∂round n) = _
    rw [integral_neg]
  change (∫ x, (U x^2/2)*lapS g x ∂round n) =
    ∫ x, (-(U x*D x)+‖G x‖^2)*g x ∂round n
  rw [hSum]
  linarith only [hChain]

theorem weightedH2X_volume_charge (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s : ℝ) (u : RoundDomain n) :
    ∀ᵐ x ∂round n, ρ x * weightedH2X p h.1.continuous s u x = s * roundH2D n u x := by
  let D := roundH2D n u
  let X := weightedH2X p h.1.continuous s u
  let k := fun x => (p.positiveExtension x)⁻¹
  have hk := (p.continuous_positiveExtension h.1.continuous).inv₀
    (fun x => (p.positiveExtension_pos x).ne')
  let M := roundMul (round_support n) k hk
  have hX : X =ᵐ[round n] M (s • D) :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae (M (s • D)))
  filter_upwards [hX, roundMul_ae (round_support n) hk (s • D),
    Lp.coeFn_smul s D,p.positiveExtension_ae,round_support n] with x hx hm hs hp hr
  change ρ x * X x = s * D x
  rw [hx, show M (s • D) x = k x * (s • D) x from hm, hs,Pi.smul_apply,smul_eq_mul]
  dsimp only [k]
  rw [hp]
  field_simp [(h.2.2.2 x hr).1.ne']

/-- The mass resolvent identity for the actual weak second marker, on
the physical round volume representative. -/
theorem secondMarkerGraph_volume_charge (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n) :
    let F := secondMarkerGraph hn p h hs hδ w
    let e := roundH2Value (F-w)
    ∀ᵐ x ∂round n, ρ x * e x = -(δ*s * roundH2D n F x) := by
  let F := secondMarkerGraph hn p h hs hδ w
  let X := weightedH2X p h.1.continuous s
  let V := weightedH2Value p
  let U := roundH2Value (F-w)
  have hcharge := (secondMarkerGraph_bounds hn p h hs hδ w).1
  change X ((-δ) • F) = V (F-w) at hcharge
  rw [map_smul] at hcharge
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V (F-w) =ᵐ[round n] U := hAC (p.volumeToWeighted_ae U)
  have hX : (-δ) • X F =ᵐ[round n] fun x => (-δ)*X F x := hAC
    ((Lp.coeFn_smul (-δ) (X F)).mono fun x hx => by rw [hx,Pi.smul_apply,smul_eq_mul])
  filter_upwards [hV,hX,weightedH2X_volume_charge p h s F] with x hv hx ht
  change ρ x * U x = _
  rw [← hv, ← hcharge,hx]
  linear_combination -δ * ht

/-- The two weak sources of (P:19), with the actual volume gradient of
the weak error and the actual volume Laplacian of the marker. -/
theorem secondMarkerGraph_weak_laplacian (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n)
    (hSmall : ∀ᵐ x ∂round n, |roundH2Value (secondMarkerGraph hn p h hs hδ w-w) x| ≤ 1)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    let F := secondMarkerGraph hn p h hs hδ w
    let e := F-w
    let U := roundH2Value e
    let G := roundH2Gradient e
    let Dw := roundH2D n w
    (∫ x, (U x^2/2)*lapS g x ∂round n) =
      ∫ x, (ρ x * U x^2/(δ*s) + ‖G x‖^2 + U x * Dw x)*g x ∂round n := by
  let F := secondMarkerGraph hn p h hs hδ w
  let e := F-w
  let U := roundH2Value e
  let G := roundH2Gradient e
  let DF := roundH2D n F
  let D := roundH2D n e
  let Dw := roundH2D n w
  change (∫ x, (U x^2/2)*lapS g x ∂round n) =
    ∫ x, (ρ x * U x^2/(δ*s) + ‖G x‖^2 + U x * Dw x)*g x ∂round n
  have hw := weak_round_square_laplacian hn e hSmall hg
  dsimp only at hw
  rw [hw]
  have hDD : D =ᵐ[round n] fun x => DF x - Dw x := by
    change roundH2D n (F-w) =ᵐ[round n] _
    rw [map_sub]
    exact (Lp.coeFn_sub DF Dw).mono fun x hx => by rw [hx,Pi.sub_apply]
  apply integral_congr_ae
  filter_upwards [secondMarkerGraph_volume_charge hn p h hs hδ w,hDD] with x hC hD
  change ρ x * U x = -(δ*s*DF x) at hC
  change (-(U x*D x)+‖G x‖^2)*g x = (ρ x*U x^2/(δ*s)+‖G x‖^2+U x*Dw x)*g x
  have he : ρ x * U x^2/(δ*s) = -(U x*DF x) := by
    apply (div_eq_iff (mul_pos hδ hs).ne').2
    linear_combination U x * hC
  change D x = DF x - Dw x at hD
  rw [hD, he]
  ring

end YauGap.Endpoint
