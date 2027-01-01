module

public import Gap.Recovery.RoundClassicalHeat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Selection Moving
open scoped InnerProductSpace ContDiff Topology

theorem lapS_sub_smooth {n : ℕ} {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lapS (f - g) = lapS f - lapS g := by
  have hgNeg : ContDiff ℝ ∞ ((-1 : ℝ) • g) := by
    change ContDiff ℝ ∞ (fun y => (-1 : ℝ) • g y)
    exact hg.const_smul (-1)
  have he : (f - g) = f + (-1 : ℝ) • g := by
    funext x
    change f x - g x = f x + (-1 : ℝ) * g x
    ring
  funext x
  change LinearMap.trace ℝ (Amb n) (hessS (f - g) x).toLinearMap = _
  rw [he, hessS_add hf hgNeg, hessS_smul _ hg, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  change lapS f x + (-1 : ℝ) * lapS g x = lapS f x - lapS g x
  ring

theorem solvesRoundHeat_sub {n : ℕ} {f g : Amb n → ℝ} {u v : ℝ → Amb n → ℝ}
    (hu : SolvesRoundHeat f u) (hv : SolvesRoundHeat g v) :
    SolvesRoundHeat (f - g) (fun t x => u t x - v t x) := by
  refine ⟨hu.1.sub hv.1, fun t ht => (hu.2.1 t ht).sub (hv.2.1 t ht), ?_, ?_⟩
  · intro x hx
    exact congrArg₂ (· - ·) (hu.2.2.1 x hx) (hv.2.2.1 x hx)
  · intro t ht x hx
    change HasDerivAt (fun r => u r x - v r x) (lapS (u t - v t) x) t
    rw [lapS_sub_smooth (hu.2.1 t ht) (hv.2.1 t ht)]
    exact (hu.2.2.2 t ht x hx).sub (hv.2.2.2 t ht x hx)

/-- Derivative of the square mass on the physical sphere. The only
domination needed is a positive-time local bound on the Laplacian and
the uniform bound already implied by the positive Markov heat action. -/
theorem round_heat_energy_derivative {n : ℕ} {f : Amb n → ℝ} {u : ℝ → Amb n → ℝ}
    (h : SolvesRoundHeat f u) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C) {t : ℝ} (ht : 0 < t)
    (hLap : ∃ s ∈ 𝓝 t, s ⊆ Ioi (0 : ℝ) ∧ ∃ B : ℝ,
      ∀ r ∈ s, ∀ x, ‖x‖ = Real.sqrt n → |lapS (u r) x| ≤ B) :
    HasDerivAt (fun r => ∫ x, (u r x) ^ 2 ∂round n)
      (∫ x, 2 * u t x * lapS (u t) x ∂round n) t := by
  obtain ⟨s, hs, hsPos, B, hB⟩ := hLap
  let F : ℝ → Amb n → ℝ := fun r x => (u r x) ^ 2
  let F' : ℝ → Amb n → ℝ := fun r x => 2 * u r x * lapS (u r) x
  have hFMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (round n) :=
    (show ∀ᶠ r in 𝓝 t, r ∈ s from hs).mono fun r hr =>
      ((h.2.1 r (hsPos hr)).continuous.pow 2).aestronglyMeasurable
  have hFi : Integrable (F t) (round n) :=
    round_integrable_of_continuous ((h.2.1 t ht).continuous.pow 2)
  have hF'M : AEStronglyMeasurable (F' t) (round n) :=
    (((h.2.1 t ht).continuous.const_mul 2).mul (contDiff_lapS (h.2.1 t ht)).continuous).aestronglyMeasurable
  have hFB : ∀ᵐ x ∂round n, ∀ r ∈ s, ‖F' r x‖ ≤ 2 * C * B := by
    apply (round_support n).mono
    intro x hx r hr
    simp only [F', Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hBound r (hsPos hr).le x hx) (by norm_num))
      (hB r hr x hx) (abs_nonneg _) (mul_nonneg (by norm_num) hC)
  have hDiff : ∀ᵐ x ∂round n, ∀ r ∈ s, HasDerivAt (F · x) (F' r x) r := by
    apply (round_support n).mono
    intro x hx r hr
    change HasDerivAt ((fun t : ℝ => u t x) ^ (2 : ℕ)) (2 * u r x * lapS (u r) x) r
    simpa using (h.2.2.2 r (hsPos hr) x hx).pow 2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFMeas hFi hF'M hFB
    (integrable_const (2 * C * B)) hDiff).2

/-- Energy uniqueness at zero data, directly for the actual weak L²
round heat solution induced by a classical path. -/
theorem round_heat_zero_of_zero_initial {n : ℕ} (hn : 0 < n)
    {u : ℝ → Amb n → ℝ} (h : SolvesRoundHeat (0 : Amb n → ℝ) u)
    (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C)
    (hLap : ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})) :
    ∀ t ≥ 0, u t =ᵐ[round n] 0 := by
  let E : ℝ → ℝ := fun t => ∫ x, (u t x) ^ 2 ∂round n
  have hZero : E 0 = 0 := by
    unfold E
    rw [integral_congr_ae (show (fun x => u 0 x ^ 2) =ᵐ[round n] (fun _ => (0 : ℝ)) from
      (round_support n).mono fun x hx => by simp [h.2.2.1 x hx])]
    simp
  have hf : ContDiff ℝ ∞ (0 : Amb n → ℝ) := contDiff_const
  let U := classicalRoundHeatLp 0 hf u h
  have hE : ContinuousOn E (Ici 0) := by
    apply ((classicalRoundHeatLp_continuousOn hf h C hBound).norm.pow 2).congr
    intro t ht
    change E t = ‖U t‖ ^ 2
    rw [real_Lp_normSq]
    exact integral_congr_ae ((classicalRoundHeatLp_ae hf h ht).symm.mono fun x hx =>
      congrArg (· ^ (2 : ℕ)) hx)
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt E
      (-(2 * ∫ x, ‖gradS (u t) x‖ ^ 2 ∂round n)) t := by
    apply (round_heat_energy_derivative h C hC hBound ht (round_heat_local_lap_bound u hLap ht)).congr_deriv
    have hG := Geometry.round_green hn (h.2.1 t ht) (h.2.1 t ht)
    simp only [real_inner_self_eq_norm_sq] at hG
    simp_rw [mul_assoc, integral_const_mul, hG]
    ring
  have hA : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hE
    · rw [interior_Ici]
      exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hD t ht).deriv]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _))
  intro t ht
  have hEt : E t = 0 := le_antisymm ((hA le_rfl ht ht).trans_eq hZero)
    (integral_nonneg fun x => sq_nonneg (u t x))
  have hI : Integrable (fun x => (u t x) ^ 2) (round n) := by
    apply (Lp.memLp (U t)).integrable_sq.congr
    exact (classicalRoundHeatLp_ae hf h ht).mono fun x hx => congrArg (· ^ (2 : ℕ)) hx
  exact ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u t x)) hI).1 hEt).mono
    fun x hx => mul_self_eq_zero.mp (by simpa only [pow_two, Pi.zero_apply] using hx)

/-- Energy uniqueness for two solutions with the same initial datum. -/
theorem round_heat_unique_ae {n : ℕ} (hn : 0 < n) {f : Amb n → ℝ}
    {u v : ℝ → Amb n → ℝ} (hu : SolvesRoundHeat f u) (hv : SolvesRoundHeat f v)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |u t x| ≤ C)
    (hV : ∀ t ≥ 0, ∀ x, ‖x‖ = Real.sqrt n → |v t x| ≤ D)
    (hLapU : ContinuousOn (fun p : ℝ × Amb n => lapS (u p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}))
    (hLapV : ContinuousOn (fun p : ℝ × Amb n => lapS (v p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n})) :
    ∀ t ≥ 0, u t =ᵐ[round n] v t := by
  have h : SolvesRoundHeat 0 (fun t x => u t x - v t x) :=
    sub_self f ▸ solvesRoundHeat_sub hu hv
  have hBound (t : ℝ) (ht : 0 ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      |u t x - v t x| ≤ C + D :=
    (show |u t x - v t x| ≤ |u t x| + |v t x| by simpa using abs_sub_le (u t x) 0 (v t x)).trans
      (add_le_add (hU t ht x hx) (hV t ht x hx))
  have hLap : ContinuousOn (fun p : ℝ × Amb n => lapS (fun x => u p.1 x - v p.1 x) p.2)
      (Ioi (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}) := by
    apply (hLapU.sub hLapV).congr
    intro p hp
    change lapS (u p.1 - v p.1) p.2 = lapS (u p.1) p.2 - lapS (v p.1) p.2
    rw [lapS_sub_smooth (hu.2.1 p.1 hp.1) (hv.2.1 p.1 hp.1)]
    rfl
  intro t ht
  exact (round_heat_zero_of_zero_initial hn h (C + D) (add_nonneg hC hD) hBound hLap t ht).mono
    fun x hx => sub_eq_zero.mp hx

theorem solvesRoundHeat_time_shift {n : ℕ} {f : Amb n → ℝ} {u : ℝ → Amb n → ℝ}
    (h : SolvesRoundHeat f u) {s : ℝ} (hs : 0 ≤ s) :
    SolvesRoundHeat (u s) (fun t => u (t+s)) := by
  refine ⟨?_, fun t ht => h.2.1 (t+s) (add_pos_of_pos_of_nonneg ht hs), ?_, ?_⟩
  · exact h.1.comp (((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn)
      (fun p hp => ⟨add_nonneg hp.1 hs, hp.2⟩)
  · intro x _
    simp
  · intro t ht x hx
    simpa [Function.comp_def] using
      (h.2.2.2 (t+s) (add_pos_of_pos_of_nonneg ht hs) x hx).comp t ((hasDerivAt_id t).add_const s)

end YauGap.Recovery
