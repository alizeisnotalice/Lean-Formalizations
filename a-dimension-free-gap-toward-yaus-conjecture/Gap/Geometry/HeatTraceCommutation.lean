module

public import Gap.Geometry.HeatTraceCorrelation

/-! # Commutation of the classical heat and the round Laplace–Beltrami operator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {K : RoundKernel n}

theorem round_heat_pair_symm (hK : IsRoundHeatKernel K) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : 0 < t) :
    (∫ x, heatApply K t f x * g x ∂round n) = ∫ x, f x * heatApply K t g x ∂round n := by
  let U := classicalRoundHeatLp f hf _ (hK.2.2.2 f hf)
  let V := classicalRoundHeatLp g hg _ (hK.2.2.2 g hg)
  have hf0 : U 0 =ᵐ[round n] f := by
    have hZ : heatApply K 0 f = f := funext fun x => by simp [heatApply]
    simpa only [hZ] using classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) (t := 0) le_rfl
  have hg0 : V 0 =ᵐ[round n] g := by
    have hZ : heatApply K 0 g = g := funext fun x => by simp [heatApply]
    simpa only [hZ] using classicalRoundHeatLp_ae hg (hK.2.2.2 g hg) (t := 0) le_rfl
  rw [← roundL2_inner_of_ae (classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) ht.le) hg0,
    ← roundL2_inner_of_ae hf0 (classicalRoundHeatLp_ae hg (hK.2.2.2 g hg) ht.le)]
  change ⟪U t,V 0⟫_ℝ = ⟪U 0,V t⟫_ℝ
  rw [show U t = roundHeatL2 hK ht (U 0) from classicalRoundHeat_profile_apply hK hf ht,
    show V t = roundHeatL2 hK ht (V 0) from classicalRoundHeat_profile_apply hK hg ht]
  exact roundHeatL2_symmetric hK ht _ _

theorem round_lap_pair_symm (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, lapS f x * g x ∂round n) = ∫ x, f x * lapS g x ∂round n := by
  have he : (∫ x, ⟪gradS f x,gradS g x⟫_ℝ ∂round n) =
      ∫ x, ⟪gradS g x,gradS f x⟫_ℝ ∂round n :=
    integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  rw [round_green hn hf hg, round_green hn hg hf] at he
  simpa only [mul_comm] using neg_injective he

theorem round_heat_lap_comm (hn : 0 < n) (hK : IsRoundHeatKernel K)
    (hLap : RoundHeatJointLaplacian K) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    lapS (heatApply K t f) x = heatApply K t (lapS f) x := by
  let u := heatApply K t f
  let v := heatApply K t (lapS f)
  let w := fun z => lapS u z - v z
  have huS := hK.2.2.2 f hf
  have hvS := hK.2.2.2 (lapS f) (contDiff_lapS hf)
  have hu : ContDiff ℝ ∞ u := huS.2.1 t ht
  have hv : ContDiff ℝ ∞ v := hvS.2.1 t ht
  have hw : ContDiff ℝ ∞ w := (contDiff_lapS hu).sub hv
  have hTest (g : Amb n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ z, lapS u z * g z ∂round n) = ∫ z, v z * g z ∂round n := by
    let k := fun s => heatApply K s g
    have hkS := hK.2.2.2 g hg
    have hk : ContDiff ℝ ∞ (k t) := hkS.2.1 t ht
    have hD := round_integral_heat_test_derivative huS hg ht
      (round_heat_local_lap_bound (fun s => heatApply K s f) (hLap f hf) ht)
    have hE := round_integral_heat_test_derivative hkS hf ht
      (round_heat_local_lap_bound k (hLap g hg) ht)
    have hEq : (fun s => ∫ z, heatApply K s f z * g z ∂round n) =ᶠ[𝓝 t]
        fun s => ∫ z, k s z * f z ∂round n := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simpa only [mul_comm, k] using round_heat_pair_symm hK hf hg hs
    have hSame := hD.unique (hE.congr_of_eventuallyEq hEq)
    change (∫ z, lapS u z * g z ∂round n) = ∫ z, lapS (k t) z * f z ∂round n at hSame
    rw [hSame, round_lap_pair_symm hn hk hf]
    simpa only [mul_comm, v, k] using (round_heat_pair_symm hK (contDiff_lapS hf) hg ht).symm
  have hRound := isotropic_round_stress hn
  have hW : (∫ z, w z ^ 2 ∂round n) = 0 := by
    have hI : Integrable (fun z => lapS u z * w z) (round n) :=
      hRound.integrable ((contDiff_lapS hu).continuous.mul hw.continuous)
    have hJ : Integrable (fun z => v z * w z) (round n) :=
      hRound.integrable (hv.continuous.mul hw.continuous)
    calc
      _ = ∫ z, lapS u z * w z - v z * w z ∂round n := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by dsimp [w]; ring
      _ = 0 := by rw [integral_sub hI hJ, hTest w hw, sub_self]
  have hZero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg (w z))
    (hRound.integrable (hw.continuous.pow 2))).mp hW
  have hOn : w x ^ 2 = (0 : ℝ) :=
    round_eq_on_sphere_of_ae hn (hw.continuous.pow 2) continuous_const hZero hx
  exact sub_eq_zero.mp (by simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hOn)

theorem round_heat_time_deriv (hn : 0 < n) (hK : IsRoundHeatKernel K)
    (hLap : RoundHeatJointLaplacian K) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    HasDerivAt (fun s => heatApply K s f x) (heatApply K t (lapS f) x) t := by
  rw [← round_heat_lap_comm hn hK hLap hf ht hx]
  exact (hK.2.2.2 f hf).2.2.2 t ht x hx

end YauGap.Geometry
