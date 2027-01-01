module

public import Gap.Recovery.RoundHeatWeak
public import Gap.Recovery.LpHeatContinuity
public import Gap.Recovery.RoundPositiveTrace
public import Gap.Selection.HeatTargets
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter Moving YauGap.Limit Selection
open scoped InnerProductSpace ContDiff Topology

def classicalRoundHeatLp {n : ℕ} (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f)
    (u : ℝ → Amb n → ℝ) (h : SolvesRoundHeat f u) (t : ℝ) : Lp ℝ 2 (round n) :=
  if ht : 0 < t then
    (memLp_roundSupport (round_support n) (h.2.1 t ht).continuous).toLp (u t)
  else (memLp_roundSupport (round_support n) hf.continuous).toLp f

theorem classicalRoundHeatLp_ae {n : ℕ} {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u) {t : ℝ} (ht : 0 ≤ t) :
    classicalRoundHeatLp f hf u h t =ᵐ[round n] u t := by
  unfold classicalRoundHeatLp
  split_ifs with hPos
  · exact MemLp.coeFn_toLp _
  · have ht' : t = 0 := le_antisymm (le_of_not_gt hPos) ht
    subst t
    exact (MemLp.coeFn_toLp _).trans ((round_support n).mono fun x hx => (h.2.2.1 x hx).symm)

theorem classicalRoundHeatLp_continuousOn {n : ℕ} {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u) (C : ℝ)
    (hBound : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C) :
    ContinuousOn (classicalRoundHeatLp f hf u h) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have hEvent : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, t ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
  apply lp_tendsto_of_pointwise_bounded (round n) _ _ u (u t₀) (2 * C)
  · exact hEvent.mono fun t ht => classicalRoundHeatLp_ae hf h ht
  · exact classicalRoundHeatLp_ae hf h ht₀
  · filter_upwards [hEvent] with t ht
    exact (round_support n).mono fun x hx => by
      calc
        |u t x - u t₀ x| ≤ |u t x| + |u t₀ x| := by
          simpa using abs_sub_le (u t x) 0 (u t₀ x)
        _ ≤ C + C := add_le_add (hBound t ht x hx) (hBound t₀ ht₀ x hx)
        _ = _ := by ring
  · apply (round_support n).mono
    intro x hx
    have hc := h.1.comp (continuous_id.continuousOn.prodMk continuousOn_const)
      (show MapsTo (fun t : ℝ => (t,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt n}) from fun t ht => ⟨ht, hx⟩)
    exact hc t₀ ht₀

theorem classicalRoundHeatLp_norm_le {n : ℕ} {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ‖classicalRoundHeatLp f hf u h t‖ ≤ C := by
  let z := classicalRoundHeatLp f hf u h t
  apply (sq_le_sq₀ (norm_nonneg z) hC).mp
  rw [real_Lp_normSq]
  have hPoint : ∀ᵐ x ∂round n, |z x| ≤ C := by
    filter_upwards [classicalRoundHeatLp_ae hf h ht, round_support n] with x hx hs
    change classicalRoundHeatLp f hf u h t x = u t x at hx
    change |classicalRoundHeatLp f hf u h t x| ≤ C
    rw [hx]
    exact hBound t ht x hs
  have hInt : Integrable (fun x => z x ^ 2) (round n) := (Lp.memLp z).integrable_sq
  have hMon := integral_mono_ae hInt (integrable_const (C ^ 2)) (hPoint.mono fun x hx => by
    change z x ^ 2 ≤ C ^ 2
    rw [← sq_abs (z x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _)
  simpa using hMon

/-- Differentiation of an actual classical heat orbit against a smooth
test. The local positive-time bound is a bound only on the physical
sphere and does not impose any initial time derivative. -/
theorem round_integral_heat_test_derivative
    {n : ℕ} {f : Amb n → ℝ} {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : 0 < t)
    (hLap : ∃ s ∈ 𝓝 t, s ⊆ Ioi (0 : ℝ) ∧ ∃ B : ℝ,
      ∀ r ∈ s, ∀ x, ‖x‖ = Real.sqrt n → |lapS (u r) x| ≤ B) :
    HasDerivAt (fun r => ∫ x, u r x * φ x ∂round n)
      (∫ x, lapS (u t) x * φ x ∂round n) t := by
  obtain ⟨s, hs, hsPos, B, hB⟩ := hLap
  let F : ℝ → Amb n → ℝ := fun r x => u r x * φ x
  let F' : ℝ → Amb n → ℝ := fun r x => lapS (u r) x * φ x
  have hBM : Integrable (fun x => B * |φ x|) (round n) :=
    round_integrable_of_continuous (hφ.continuous.abs.const_mul B)
  have hFMeet : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (round n) := by
    filter_upwards [hs] with r hr
    exact (((h.2.1 r (hsPos hr)).continuous).mul hφ.continuous).aestronglyMeasurable
  have hF0 : Integrable (F t) (round n) :=
    round_integrable_of_continuous (((h.2.1 t ht).continuous).mul hφ.continuous)
  have hF'0 : AEStronglyMeasurable (F' t) (round n) :=
    (((contDiff_lapS (h.2.1 t ht)).continuous).mul hφ.continuous).aestronglyMeasurable
  have hFB : ∀ᵐ x ∂round n, ∀ r ∈ s, ‖F' r x‖ ≤ B * |φ x| :=
    (round_support n).mono fun x hx r hr => by
      simp only [F', Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB r hr x hx) (abs_nonneg _)
  have hF' : ∀ᵐ x ∂round n, ∀ r ∈ s, HasDerivAt (F · x) (F' r x) r :=
    (round_support n).mono fun x hx r hr => (h.2.2.2 r (hsPos hr) x hx).mul_const (φ x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFMeet hF0 hF'0 hFB hBM hF').2

theorem classicalRoundHeatLp_weakDerivative
    {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u)
    {t : ℝ} (ht : 0 < t)
    (hLap : ∃ s ∈ 𝓝 t, s ⊆ Ioi (0 : ℝ) ∧ ∃ B : ℝ,
      ∀ r ∈ s, ∀ x, ‖x‖ = Real.sqrt n → |lapS (u r) x| ≤ B)
    (φ : SmoothSphereTests n) :
    let v := smoothRoundH2 (round n) (round_support n) φ.val (SmoothSphereTests.smooth φ)
    HasDerivAt (fun r => ⟪roundH2Value v, classicalRoundHeatLp f hf u h r⟫_ℝ)
      (-⟪roundH2D n v, classicalRoundHeatLp f hf u h t⟫_ℝ) t := by
  let hφ := SmoothSphereTests.smooth φ
  let v := smoothRoundH2 (round n) (round_support n) φ.val hφ
  have hφJ : roundH2Value v =ᵐ[round n] φ.val :=
    (memLp_roundSupport (round_support n) hφ.continuous).coeFn_toLp
  have hS : (fun r => ∫ x, u r x * φ.val x ∂round n) =ᶠ[𝓝 t]
      fun r => ⟪roundH2Value v, classicalRoundHeatLp f hf u h r⟫_ℝ := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφJ, classicalRoundHeatLp_ae hf h (le_of_lt hr)] with x hx hu
    rw [hx, hu]
    rfl
  have hD := round_integral_heat_test_derivative h hφ ht hLap
  have hD' := hD.congr_of_eventuallyEq hS.symm
  apply hD'.congr_deriv
  have hGreen :
      (∫ x, lapS (u t) x * φ.val x ∂round n) = ∫ x, u t x * lapS φ.val x ∂round n := by
    have h1 := Geometry.round_green hn (h.2.1 t ht) hφ
    have h2 := Geometry.round_green hn hφ (h.2.1 t ht)
    have hc : (∫ x, ⟪gradS (u t) x, gradS φ.val x⟫_ℝ ∂round n) =
        ∫ x, ⟪gradS φ.val x, gradS (u t) x⟫_ℝ ∂round n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => real_inner_comm (gradS φ.val x) (gradS (u t) x)
    simpa only [mul_comm] using neg_injective (h1.symm.trans (hc.trans h2))
  change (∫ x, lapS (u t) x * φ.val x ∂round n) =
    -⟪roundH2D n v, classicalRoundHeatLp f hf u h t⟫_ℝ
  rw [hGreen, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [roundH2D_smooth_ae hφ, classicalRoundHeatLp_ae hf h ht.le] with x hx hu
  change u t x * lapS φ.val x = -((classicalRoundHeatLp f hf u h t x) * (roundH2D n v x))
  rw [hx, hu, mul_neg, neg_neg]

/-- Joint continuity of the classical Laplacian for positive time gives
the precise local domination used when differentiating L² test moments. -/
theorem round_heat_local_lap_bound {n : ℕ} (u : ℝ → Amb n → ℝ)
    (hJoint : ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}))
    {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ 𝓝 t, s ⊆ Ioi (0 : ℝ) ∧ ∃ B : ℝ,
      ∀ r ∈ s, ∀ x, ‖x‖ = Real.sqrt n → |lapS (u r) x| ≤ B := by
  let s : Set ℝ := Icc (t / 2) (t + 1)
  let S : Set (Amb n) := sphere (0 : Amb n) (Real.sqrt n)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hsPos : s ⊆ Ioi (0 : ℝ) := by
    intro r hr
    exact (half_pos ht).trans_le hr.1
  have hSub : s ×ˢ S ⊆ Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n} := by
    intro p hp
    exact ⟨hsPos hp.1, by
      change ‖p.2‖ = Real.sqrt n
      simpa only [S, mem_sphere, dist_zero_right] using hp.2⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : Amb n) _)).exists_bound_of_continuousOn
    (hJoint.mono hSub)
  refine ⟨s, hs, hsPos, B, fun r hr x hx => ?_⟩
  exact hB (r,x) ⟨hr, by simpa only [S, mem_sphere, dist_zero_right] using hx⟩

/-- Identification from a real classical round heat solution directly to
both the pointwise Laplace integral and the physical shifted operator.
Boundedness is the usual maximum-principle estimate on the physical
sphere. Joint Laplacian continuity is used only at positive times. -/
theorem round_classical_heatLaplace_resolvent
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat f u) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C)
    (hLap : ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})) :
    ∃ z : RoundDomain n,
      shiftedRoundLoad a 1 z = (memLp_roundSupport (round_support n) hf.continuous).toLp f ∧
      roundH2Value z =ᵐ[round n] fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * u t x := by
  classical
  let U := classicalRoundHeatLp f hf u h
  let S : Set (ℝ × Amb n) := Ici (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}
  let g : ℝ × Amb n → ℝ := S.indicator (fun p => u p.1 p.2)
  have hSphere : MeasurableSet {x : Amb n | ‖x‖ = Real.sqrt n} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hg : Measurable g := by
    have hp : Measurable (S.piecewise (fun p => u p.1 p.2) (fun _ => (0 : ℝ))) :=
      h.1.measurable_piecewise continuous_const.continuousOn (measurableSet_Ici.prod hSphere)
    convert hp using 1
    funext p
    by_cases hs : p ∈ S <;> simp [g, Set.piecewise, hs]
  have hG : ∀ t x, |g (t,x)| ≤ C := by
    intro t x
    by_cases hx : (t,x) ∈ S
    · exact (show |g (t,x)| = |u t x| by rw [show g (t,x) = u t x from indicator_of_mem hx _])
        ▸ hBound t hx.1 x hx.2
    · have he : g (t,x) = 0 := indicator_of_notMem hx _
      simpa [he] using hC
  have hRep : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t =ᵐ[round n] fun x => g (t,x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [classicalRoundHeatLp_ae hf h (le_of_lt ht), round_support n] with x hx hs
    exact hx.trans
      (indicator_of_mem (show (t,x) ∈ S from ⟨le_of_lt ht, hs⟩) (fun p => u p.1 p.2)).symm
  have hCont := classicalRoundHeatLp_continuousOn hf h C hBound
  have hMeas : AEStronglyMeasurable U (volume.restrict (Ioi (0 : ℝ))) :=
    (hCont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨z, hzEq, hzLap⟩ := round_heatLaplace_weak_resolvent_ae hn ha U g C C hMeas
    (fun t ht => classicalRoundHeatLp_norm_le hf h C hC hBound ht.le)
    (hCont 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl))
    (fun φ t ht => classicalRoundHeatLp_weakDerivative hn hf h ht
      (round_heat_local_lap_bound u hLap ht) φ)
    hg hG hRep
  refine ⟨z, hzEq.trans ?_, hzLap.trans ?_⟩
  · simp [U, classicalRoundHeatLp]
  · apply (round_support n).mono
    intro x hx
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show g (t,x) = u t x from indicator_of_mem (show (t,x) ∈ S from ⟨ht.le, hx⟩) _]

/-- Positivity and probability normalization of the actual kernel imply
supremum norm contraction on the physical sphere. -/
theorem round_heatKernel_apply_abs_le {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hf : Continuous f) (C : ℝ)
    (hBound : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |heatApply K t f x| ≤ C := by
  by_cases hZero : t = 0
  · simpa [heatApply, hZero] using hBound x hx
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hZero)
  have hc : Continuous (K t x) := (hK.1 t ht').continuous.comp (continuous_const.prodMk continuous_id)
  unfold heatApply
  rw [ite_eq_right hZero, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hGe : ∀ᵐ y ∂round n, ‖K t x y * f y‖ ≤ K t x y * C := by
    apply (round_support n).mono
    intro y hy
    have hp : 0 ≤ K t x y := (hK.2.1 t ht' x y hx hy).1.le
    rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hBound y hy) hp
  calc
    _ ≤ ∫ y, K t x y * C ∂round n :=
      integral_mono_ae ((round_integrable_of_continuous (hc.mul hf)).norm)
        ((round_integrable_of_continuous hc).mul_const C) hGe
    _ = C := by rw [integral_mul_const, hK.2.2.1 t ht' x hx, one_mul]

theorem round_heatKernel_apply_nonneg {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hF : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ heatApply K t f x := by
  by_cases hZero : t = 0
  · simpa [heatApply, hZero] using hF x hx
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hZero)
  rw [heatApply, ite_eq_right hZero]
  exact integral_nonneg_of_ae <| (round_support n).mono fun y hy =>
    mul_nonneg (hK.2.1 t ht' x y hx hy).1.le (hF y hy)

theorem round_heatKernel_Laplace_resolvent
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : RoundKernel n} (hK : IsRoundHeatKernel K) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ C)
    (hLap : ContinuousOn (fun p : ℝ × Amb n => lapS (heatApply K p.1 f) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})) :
    ∃ z : RoundDomain n,
      shiftedRoundLoad a 1 z = (memLp_roundSupport (round_support n) hf.continuous).toLp f ∧
      roundH2Value z =ᵐ[round n] fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * heatApply K t f x :=
  round_classical_heatLaplace_resolvent hn ha hf (hK.2.2.2 f hf) C hC
    (fun _ ht _ hx => round_heatKernel_apply_abs_le hK hf.continuous C hF ht hx)
    hLap

end YauGap.Recovery
