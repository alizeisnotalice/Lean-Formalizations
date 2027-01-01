module

public import Gap.Geometry.HeatTraceCommutation

/-! # Energy dissipation for actual smooth scalar heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {K : RoundKernel n}

theorem round_heat_pair_apply (hK : IsRoundHeatKernel K)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContinuousOn (fun a => ∫ x, heatApply K a f x * g x ∂round n) (Ici (0 : ℝ)) := by
  let U := classicalRoundHeatLp f hf _ (hK.2.2.2 f hf)
  let V := (memLp_roundSupport (round_support n) hg.continuous).toLp g
  have hv : V =ᵐ[round n] g := MemLp.coeFn_toLp _
  have hC : ContinuousOn U (Ici 0) := classicalRoundHeat_profile_cont hK hf
  apply (hC.inner (continuousOn_const (c := V))).congr
  intro a ha
  exact (roundL2_inner_of_ae (classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) ha) hv).symm

theorem round_heat_pair_two (hn : 0 < n) (hK : IsRoundHeatKernel K)
    (hLap : RoundHeatJointLaplacian K)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : 0 < t) :
    (∫ x, heatApply K t f x * heatApply K t g x ∂round n) =
      ∫ x, heatApply K (2*t) f x * g x ∂round n := by
  have hf' := (hK.2.2.2 f hf).2.1 t ht
  rw [← round_heat_pair_symm hK hf' hg ht]
  apply integral_congr_ae
  exact (round_support n).mono fun x hx => by
    change heatApply K t (heatApply K t f) x * g x = heatApply K (2*t) f x * g x
    rw [two_mul, round_heatKernel_semigroup_smooth hn hK hLap hf ht ht hx]

theorem round_heat_dirichlet_contract (hn : 0 < n) (hK : IsRoundHeatKernel K)
    (hLap : RoundHeatJointLaplacian K) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖gradS (heatApply K t f) x‖ ^ 2 ∂round n) ≤
      ∫ x, ‖gradS f x‖ ^ 2 ∂round n := by
  let u := fun a => heatApply K a f
  let v := lapS f
  let q := fun a => ∫ x, u a x * v x ∂round n
  have hu := hK.2.2.2 f hf
  have hv : ContDiff ℝ ∞ v := contDiff_lapS hf
  have hQ : ContinuousOn q (Ici 0) := round_heat_pair_apply hK hf hv
  have hDeriv (a : ℝ) (ha : 0 < a) :
      HasDerivAt q (∫ x, heatApply K a v x * v x ∂round n) a := by
    have hD := round_integral_heat_test_derivative hu hv ha (round_heat_local_lap_bound u (hLap f hf) ha)
    apply hD.congr_deriv
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change lapS (heatApply K a f) x * v x = _
      rw [round_heat_lap_comm hn hK hLap hf ha hx]
  have hSign (a : ℝ) (ha : 0 < a) : 0 ≤ ∫ x, heatApply K a v x * v x ∂round n := by
    have h := round_heat_pair_two hn hK hLap hv hv (half_pos ha)
    rw [show 2 * (a/2) = a by ring] at h
    rw [← h]
    exact integral_nonneg fun x => mul_self_nonneg _
  obtain ⟨c, hc, hC⟩ := exists_hasDerivAt_eq_slope q
    (fun a => ∫ x, heatApply K a v x * v x ∂round n)
    (show (0 : ℝ) < 2*t by positivity)
    (hQ.mono fun x (hx : x ∈ Icc 0 (2*t)) => hx.1)
    (fun a ha => hDeriv a ha.1)
  have hPos := hSign c hc.1
  rw [hC, sub_zero] at hPos
  have hMon := sub_nonneg.mp (by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2*t by positivity)).mp hPos
    simpa only [zero_mul] using h)
  have hZ : u 0 = f := funext fun x => by simp [u,heatApply]
  have hInit : (∫ x, ‖gradS f x‖ ^ 2 ∂round n) = -q 0 := by
    unfold q
    rw [hZ]
    simpa only [real_inner_self_eq_norm_sq] using round_green hn hf hf
  have hFin : (∫ x, ‖gradS (u t) x‖ ^ 2 ∂round n) = -q (2*t) := by
    have htS : ContDiff ℝ ∞ (u t) := hu.2.1 t ht
    have hG := round_green hn htS htS
    simp only [real_inner_self_eq_norm_sq] at hG
    rw [hG]
    congr 1
    calc
      _ = ∫ x, heatApply K t f x * heatApply K t v x ∂round n := by
        apply integral_congr_ae
        exact (round_support n).mono fun x hx => by
          change _ * lapS (heatApply K t f) x = _
          rw [round_heat_lap_comm hn hK hLap hf ht hx]
      _ = _ := round_heat_pair_two hn hK hLap hf hv ht
  rw [show heatApply K t f = u t from rfl, hFin, hInit]
  exact neg_le_neg hMon

end YauGap.Geometry
