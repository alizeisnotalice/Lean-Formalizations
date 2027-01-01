module

public import Gap.Angular.WeakSmoothComposition
public import Gap.Recovery.PhysicalRecoveryNested

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Limit

variable {n : ℕ}

/-- Smooth bounded scalar composition with bounded derivative on the actual first-order
volume graph, including its weak gradient. -/
theorem volumeHOne_comp_scalar_bounded {V : Amb n → ℝ} {D : Amb n → Amb n}
    (hV : VolumeHOne V D) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B T : ℝ} (hBound : ∀ x, |f x| ≤ B) (hT : 0 ≤ T) (hDeriv : ∀ x, |deriv f x| ≤ T) :
    VolumeHOne (fun x ↦ f (V x)) (fun x ↦ deriv f (V x) • D x) := by
  let μ := round n
  obtain ⟨hVl,hDl,U,hU,hUM,hUD⟩ := hV
  let Q j := f ∘ U j
  have hQ (j : ℕ) : ContDiff ℝ ∞ (Q j) := hf.comp (hU j)
  have hUd (j : ℕ) : MemLp (gradS (U j)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS (hU j)).continuous
  have hUL (j : ℕ) : MemLp (U j) 2 μ := memLp_roundSupport (round_support n) (hU j).continuous
  let Vp := hVl.toLp V
  let Up j := (hUL j).toLp (U j)
  have hUlim : Tendsto Up atTop (𝓝 Vp) := tendsto_toLp_of_norm_sq_difference hUL hVl
    (by simpa only [Real.norm_eq_abs,sq_abs] using hUM)
  obtain ⟨k,hk,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hUlim).exists_seq_tendsto_ae
  have hP' : ∀ᵐ x ∂μ, ∀ j, Up (k j) x = U (k j) x := ae_all_iff.mpr fun j ↦ (hUL (k j)).coeFn_toLp
  have hP : ∀ᵐ x ∂μ, Tendsto (fun j ↦ U (k j) x) atTop (𝓝 (V x)) := by
    filter_upwards [hPoint,hP',hVl.coeFn_toLp] with x hx hy hz
    have hJ : Tendsto (fun j ↦ Up (k j) x) atTop (𝓝 (Vp x)) := hx
    rw [show Vp x=V x from hz] at hJ
    exact hJ.congr (fun j ↦ hy j)
  have hfd : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hMeas := hf.continuous.comp_aestronglyMeasurable hVl.aestronglyMeasurable
  have hM : AEStronglyMeasurable (fun x ↦ deriv f (V x)) μ := hfd.comp_aestronglyMeasurable hVl.aestronglyMeasurable
  have hMd (j : ℕ) : AEStronglyMeasurable (fun x ↦ deriv f (U (k j) x)) μ :=
    (hfd.comp (hU (k j)).continuous).aestronglyMeasurable
  have hPd : ∀ᵐ x ∂μ, Tendsto (fun j ↦ deriv f (U (k j) x)) atTop (𝓝 (deriv f (V x))) :=
    hP.mono fun _ hx ↦ hfd.continuousAt.tendsto.comp hx
  have hW : MemLp (fun x ↦ f (V x)) 2 μ :=
    MemLp.of_bound hMeas B (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hBound (V x))
  have hD : MemLp (fun x ↦ deriv f (V x) • D x) 2 μ := memLp_round_bdd_smul hM hDl (ae_of_all _ fun x ↦ hDeriv (V x))
  refine ⟨hW,hD,(fun j ↦ Q (k j)),(fun j ↦ hQ (k j)),?_,?_⟩
  · have hZero : (∫ _ : Amb n, (0:ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hZero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n ↦ (2*B)^2) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun j ↦ ((hQ (k j)).continuous.aestronglyMeasurable.sub hMeas).pow 2
    · refine Eventually.of_forall fun j ↦ ae_of_all μ fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hu : |Q (k j) x-f (V x)| ≤ B+B :=
        (abs_sub _ _).trans (add_le_add (hBound _) (hBound _))
      have hh := pow_le_pow_left₀ (abs_nonneg (Q (k j) x-f (V x))) hu 2
      rw [sq_abs] at hh
      change (Q (k j) x-f (V x))^2 ≤ (2*B)^2
      exact hh.trans_eq (by ring)
    · filter_upwards [hP] with x hx
      have hh := (hf.continuous.continuousAt.tendsto.comp hx).sub_const (f (V x))
      simpa only [Q,Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0)] using hh.pow 2
  · have hConv := strongLTwo_smul_convergence hMd hM hT
      (fun j ↦ ae_of_all _ fun x ↦ hDeriv (U (k j) x)) (ae_of_all _ fun x ↦ hDeriv (V x)) hPd
      (fun j ↦ hUd (k j)) hDl (hUD.comp hk.tendsto_atTop)
    have hEq (j : ℕ) : gradS (Q (k j)) = fun x ↦ deriv f (U (k j) x) • gradS (U (k j)) x :=
      round_gradient_chain ((hU (k j)).differentiable (by simp)) (hf.differentiable (by simp))
    simpa only [hEq] using hConv

end YauGap.Geometry

namespace YauGap.Recovery

open Geometry Endpoint Moving Selection
open MeasureTheory Set Filter
open scoped ContDiff Topology

theorem risingCutoff_deriv_compact {a b : ℝ} (hab : a < b) :
    HasCompactSupport (deriv (risingCutoff a b)) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
  intro x hx
  rw [mem_Icc,not_and_or,not_le,not_le] at hx
  rcases hx with hx|hx
  · have h : risingCutoff a b =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Iio a from Iio_mem_nhds hx).mono fun y hy => risingCutoff_zero hab hy.le
    rw [h.deriv_eq,deriv_const]
  · have h : risingCutoff a b =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Ioi b from Ioi_mem_nhds hx).mono fun y hy => risingCutoff_one hab hy.le
    rw [h.deriv_eq,deriv_const]

/-- All five scalar factors have bounded derivative with the constant
chosen solely from the cutoff thresholds. -/
theorem risingCutoff_deriv_bound {a b : ℝ} (hab : a < b) :
    ∃ D ≥ 0, ∀ x, |deriv (risingCutoff a b) x| ≤ D := by
  have hf : ContDiff ℝ ∞ (risingCutoff a b) := risingCutoff_smooth a b
  have hf' := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (risingCutoff a b) by simpa using hf).deriv').continuous
  exact exists_abs_bound_of_compact_support hf' (risingCutoff_deriv_compact hab)

variable {n : ℕ}

theorem recovery_rising_jet {a b : ℝ} (hab : a < b)
    {v : Amb n → ℝ} {dv : Amb n → Amb n} (hv : VolumeHOne v dv) :
    VolumeHOne (fun x => risingCutoff a b (v x)) (fun x => deriv (risingCutoff a b) (v x) • dv x) := by
  obtain ⟨D,hD,hDer⟩ := risingCutoff_deriv_bound hab
  exact volumeHOne_comp_scalar_bounded hv (risingCutoff_smooth a b)
    (fun x => (abs_of_nonneg (risingCutoff_nonneg a b x)).symm ▸ risingCutoff_le_one a b x) hD hDer

theorem recovery_descending_jet {a b : ℝ} (hab : a < b)
    {v : Amb n → ℝ} {dv : Amb n → Amb n} (hv : VolumeHOne v dv) :
    VolumeHOne (fun x => 1-risingCutoff a b (v x))
      (fun x => deriv (fun y => 1-risingCutoff a b y) (v x) • dv x) := by
  obtain ⟨D,hD,hDer⟩ := risingCutoff_deriv_bound hab
  refine volumeHOne_comp_scalar_bounded hv (B := 1) (contDiff_const.sub (risingCutoff_smooth a b))
    (fun x => ?_) hD (fun x => ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr (risingCutoff_le_one a b x))]
    exact sub_le_self _ (risingCutoff_nonneg a b x)
  · rw [(((risingCutoff_smooth a b).differentiable (by simp) x).hasDerivAt.const_sub (1:ℝ)).deriv,abs_neg]
    exact hDer x

end YauGap.Recovery
