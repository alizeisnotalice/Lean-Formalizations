module

public import Gap.Geometry.HeatTraceEnergy
public import Gap.Endpoint.RoundResidual

/-! # Differentiation of the moving scalar heat variance on a stationary measure -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {K : RoundKernel n} {τ : Measure (Amb n)} {A : Amb n → End n}

/-- The kernel equation in its integration variable, with the two joint
continuity statements needed for compactly supported differentiation. -/
def RoundKernelEvolution (K : RoundKernel n) : Prop :=
  let S := {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}
  let U := Ioi (0 : ℝ) ×ˢ (S ×ˢ S)
  ContinuousOn (fun z : ℝ × Amb n × Amb n => K z.1 z.2.1 z.2.2) U ∧
  ContinuousOn (fun z : ℝ × Amb n × Amb n => lapS (K z.1 z.2.1) z.2.2) U ∧
  ∀ r > 0, ∀ x y, x ∈ S → y ∈ S →
    HasDerivAt (fun a => K a x y) (lapS (K r x) y) r

theorem smooth_round_supported_prod_integrable (hτ : IsProbabilityMeasure τ)
    (hSupport : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt (n : ℝ)) {F : Amb n × Amb n → ℝ} (hF : Continuous F) :
    Integrable F (τ.prod (round n)) := by
  let : IsProbabilityMeasure τ := hτ
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have hτS : ∀ᵐ x ∂τ, x ∈ S := hSupport.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hωS : ∀ᵐ x ∂round n, x ∈ S :=
    (round_support n).mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hSup : ∀ᵐ p ∂τ.prod (round n), p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod hS)).mpr
      (hτS.mono fun x hx => hωS.mono fun y hy => show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  have hSc : IsCompact S := isCompact_sphere _ _
  have hh := hF.continuousOn.integrableOn_compact (μ := τ.prod (round n)) (hSc.prod hSc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSup] at hh

theorem smooth_round_prod_integrable (hA : IsStress τ A)
    {F : Amb n × Amb n → ℝ} (hF : Continuous F) :
    Integrable F (τ.prod (round n)) :=
  smooth_round_supported_prod_integrable hA.1 hA.2.1 hF

set_option maxHeartbeats 500000 in
theorem heat_variance_moving_derivative_of_support (hn : 0 < n) (hτ : IsProbabilityMeasure τ)
    (hSupport : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt (n : ℝ))
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (hJ : RoundKernelEvolution K) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    HasDerivAt (fun r => ∫ x, heatApply K (T-r) (fun y => heatApply K r f y ^ 2) x ∂τ)
      (-2 * ∫ x, heatApply K (T-s) (fun y => ‖gradS (heatApply K s f) y‖ ^ 2) x ∂τ) s := by
  let : IsProbabilityMeasure τ := hτ
  let u := fun r => heatApply K r f
  let E := fun r y => u r y ^ 2
  let F := fun r (p : Amb n × Amb n) => K (T-r) p.1 p.2 * E r p.2
  let F' := fun r (p : Amb n × Amb n) =>
    -lapS (K (T-r) p.1) p.2 * E r p.2 +
      K (T-r) p.1 p.2 * (2 * u r p.2 * lapS (u r) p.2)
  let S := {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}
  let I := Icc (s/2) ((s+T)/2)
  have hIs : I ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hI0 (r : ℝ) (hr : r ∈ I) : 0 < r := (half_pos hs).trans_le hr.1
  have hIT (r : ℝ) (hr : r ∈ I) : 0 < T-r := by
    have hh := hr.2
    change r ≤ (s+T)/2 at hh
    linarith
  have hSS : IsCompact S := by
    simpa only [S, sphere, dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hSe : MeasurableSet S := hSS.measurableSet
  have hAω : ∀ᵐ p ∂τ.prod (round n), p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hSe.prod hSe)).mpr
      (hSupport.mono fun x hx => (round_support n).mono fun y hy => ⟨hx,hy⟩)
  let z : (ℝ × Amb n × Amb n) → ℝ × Amb n × Amb n := fun r => (T-r.1, r.2)
  let w : (ℝ × Amb n × Amb n) → ℝ × Amb n := fun r => (r.1, r.2.2)
  have hZ : Continuous z := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hW : Continuous w := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hZM : MapsTo z (I ×ˢ (S ×ˢ S)) (Ioi (0 : ℝ) ×ˢ (S ×ˢ S)) :=
    fun p hp => ⟨hIT _ hp.1, hp.2⟩
  have hWM : MapsTo w (I ×ˢ (S ×ˢ S)) (Ioi (0 : ℝ) ×ˢ S) :=
    fun p hp => ⟨hI0 _ hp.1, hp.2.2⟩
  have hC : ContinuousOn (fun p : ℝ × Amb n × Amb n => F' p.1 p.2) (I ×ˢ (S ×ˢ S)) := by
    have h1 := hJ.1.comp hZ.continuousOn hZM
    have h2 := hJ.2.1.comp hZ.continuousOn hZM
    have hm : MapsTo w (I ×ˢ (S ×ˢ S)) (Ici (0 : ℝ) ×ˢ S) :=
      fun p hp => ⟨(hI0 _ hp.1).le, hp.2.2⟩
    have h3 := (hK.2.2.2 f hf).1.comp hW.continuousOn hm
    have h4 := (hLap f hf).comp hW.continuousOn hWM
    exact (h2.neg.mul (h3.pow 2)).add (h1.mul ((h3.const_mul 2).mul h4))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (hSS.prod hSS)).exists_bound_of_continuousOn hC
  have hFS (r : ℝ) (hr : r ∈ I) : Continuous (F r) :=
    (hK.1 (T-r) (hIT r hr)).continuous.mul
      (((hK.2.2.2 f hf).2.1 r (hI0 r hr)).continuous.pow 2 |>.comp continuous_snd)
  have hsi : s ∈ I := mem_of_mem_nhds hIs
  have hFM : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (τ.prod (round n)) :=
    (show ∀ᶠ r in 𝓝 s, r ∈ I from hIs).mono fun r hr => (hFS r hr).aestronglyMeasurable
  have hFM' : AEStronglyMeasurable (F' s) (τ.prod (round n)) := by
    let ψ : Amb n × Amb n → ℝ × Amb n × Amb n := fun p => (s,p)
    have hψ : Continuous ψ := continuous_const.prodMk continuous_id
    have hψm : MapsTo ψ (S ×ˢ S) (I ×ˢ (S ×ˢ S)) := fun p hp => ⟨hsi,hp⟩
    have hR : ContinuousOn (F' s) (S ×ˢ S) := by
      change ContinuousOn ((fun p : ℝ × Amb n × Amb n => F' p.1 p.2) ∘ ψ) (S ×ˢ S)
      exact hC.comp hψ.continuousOn hψm
    have hM := hR.aestronglyMeasurable (μ := τ.prod (round n)) (hSe.prod hSe)
    rwa [Measure.restrict_eq_self_of_ae_mem hAω] at hM
  have hD : ∀ᵐ p ∂τ.prod (round n), ∀ r ∈ I, HasDerivAt (fun a => F a p) (F' r p) r := by
    apply hAω.mono
    intro p hp r hr
    have hkd := (hJ.2.2 (T-r) (hIT r hr) p.1 p.2 hp.1 hp.2).comp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id r))
    have hud := ((hK.2.2.2 f hf).2.2.2 r (hI0 r hr) p.2 hp.2).pow 2
    have hm := hkd.mul hud
    apply hm.congr_deriv
    simp only [F', E, u, Nat.cast_ofNat, Pi.pow_apply, zero_sub, mul_neg, mul_one, Function.comp_def]
    ring
  have hBD : ∀ᵐ p ∂τ.prod (round n), ∀ r ∈ I, ‖F' r p‖ ≤ B :=
    hAω.mono fun p hp r hr => hB (r,p) ⟨hr,hp⟩
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIs hFM
    (smooth_round_supported_prod_integrable hτ hSupport (hFS s hsi)) hFM' hBD (integrable_const B) hD)
  have hLeft : (fun r => ∫ p, F r p ∂τ.prod (round n)) =ᶠ[𝓝 s]
      fun r => ∫ x, heatApply K (T-r) (E r) x ∂τ := by
    filter_upwards [hIs] with r hr
    rw [integral_prod _ (smooth_round_supported_prod_integrable hτ hSupport (hFS r hr))]
    simp only [F,heatApply,ite_eq_right (hIT r hr).ne']
  apply (hDiff.2.congr_of_eventuallyEq hLeft.symm).congr_deriv
  have hIntegrable : Integrable (F' s) (τ.prod (round n)) := hDiff.1
  rw [integral_prod _ hIntegrable, ← integral_const_mul]
  apply integral_congr_ae
  apply hSupport.mono
  intro x hx
  have hu := (hK.2.2.2 f hf).2.1 s hs
  have hk : ContDiff ℝ ∞ (K (T-s) x) := (hK.1 _ (sub_pos.mpr hsT)).comp
    (contDiff_const.prodMk contDiff_id)
  have hE : ContDiff ℝ ∞ (E s) := hu.pow 2
  have hAA : Integrable (fun y => -lapS (K (T-s) x) y * E s y) (round n) :=
    round_integrable_of_continuous ((contDiff_lapS hk).continuous.neg.mul hE.continuous)
  have hBB : Integrable (fun y => K (T-s) x y * (2 * u s y * lapS (u s) y)) (round n) :=
    round_integrable_of_continuous (hk.continuous.mul
      ((hu.continuous.const_mul 2).mul (contDiff_lapS hu).continuous))
  have hAA' : (∫ y, -lapS (K (T-s) x) y * E s y ∂round n) =
      -(∫ y, K (T-s) x y * lapS (E s) y ∂round n) := by
    simp only [neg_mul, integral_neg, round_lap_pair_symm hn hk hE]
  have hL (y : Amb n) (hy : y ∈ S) :
      lapS (E s) y = 2 * u s y * lapS (u s) y + 2 * ‖gradS (u s) y‖ ^ 2 := by
    have hEq : E s = u s * u s := funext fun z => by simp [E,pow_two]
    rw [hEq, YauGap.Endpoint.round_laplacian_product hn hu hu hy, real_inner_self_eq_norm_sq]
    ring
  have hI1 := round_integrable_of_continuous (hk.continuous.mul (contDiff_lapS hE).continuous)
  have hI1neg : Integrable (fun y => -(K (T-s) x y * lapS (E s) y)) (round n) := hI1.neg
  change (∫ y, -lapS (K (T-s) x) y * E s y +
    K (T-s) x y * (2 * u s y * lapS (u s) y) ∂round n) =
    -2 * heatApply K (T-s) (fun y => ‖gradS (u s) y‖ ^ 2) x
  rw [integral_add hAA hBB, hAA', ← integral_neg, ← integral_add hI1neg hBB,
    heatApply, ite_eq_right (sub_pos.mpr hsT).ne', ← integral_const_mul]
  apply integral_congr_ae
  exact (round_support n).mono fun y hy => by
    dsimp only
    rw [hL y hy]
    ring

theorem heat_variance_moving_derivative (hn : 0 < n) (hA : IsStress τ A)
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    (hJ : RoundKernelEvolution K) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    HasDerivAt (fun r => ∫ x, heatApply K (T-r) (fun y => heatApply K r f y ^ 2) x ∂τ)
      (-2 * ∫ x, heatApply K (T-s) (fun y => ‖gradS (heatApply K s f) y‖ ^ 2) x ∂τ) s :=
  heat_variance_moving_derivative_of_support hn hA.1 hA.2.1 hK hLap hJ hf hs hsT

end YauGap.Geometry
