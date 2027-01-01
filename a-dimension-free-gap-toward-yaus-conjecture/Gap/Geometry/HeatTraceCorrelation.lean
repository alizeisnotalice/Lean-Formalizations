module

public import Gap.Geometry.HeatTraceComposition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The short heat step from the round Dirichlet energy -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

private theorem slope_floor_of_halving {q r : ℝ → ℝ}
    (hq : ContinuousOn q (Ici 0)) (hr : ContinuousWithinAt r (Ici 0) 0)
    (hd : ∀ a > 0, HasDerivAt q (r a) a)
    (hm : ∀ a > 0, 2 * q (a / 2) ≤ q a + q 0) {t : ℝ} (ht : 0 < t) :
    r 0 * t ≤ q t - q 0 := by
  let a := fun k : ℕ => t / (2 : ℝ) ^ k
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have haa (k : ℕ) : a (k + 1) = a k / 2 := by simp only [a, pow_succ, div_div]
  have hab (k : ℕ) : (q (a (k+1)) - q 0) / a (k+1) ≤ (q (a k) - q 0) / a k := by
    rw [haa]
    have hm' := hm (a k) (ha k)
    rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ)]
    apply (div_le_div_iff_of_pos_right (ha k)).2
    linarith
  have hb (k : ℕ) : (q (a k) - q 0) / a k ≤ (q t - q 0) / t := by
    induction k with
    | zero => simp [a]
    | succ k hk => exact (hab k).trans hk
  have hM (k : ℕ) : ∃ c ∈ Ioo 0 (a k), r c = (q (a k) - q 0) / a k := by
    have hh := exists_hasDerivAt_eq_slope q r (ha k)
      (hq.mono (fun x (hx : x ∈ Icc 0 (a k)) => hx.1)) (fun x hx => hd x hx.1)
    simpa only [sub_zero] using hh
  choose c hc hcr using hM
  have hal : Tendsto a atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hcl : Tendsto c atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hal
      (fun k => (hc k).1.le) (fun k => (hc k).2.le)
  have hCW : Tendsto c atTop (𝓝[Ici (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcl, Eventually.of_forall fun k => (hc k).1.le⟩
  have hBound := le_of_tendsto_of_tendsto' (hr.tendsto.comp hCW) tendsto_const_nhds
    (fun k => by change r (c k) ≤ _; rw [hcr]; exact hb k)
  exact (le_div_iff₀ ht).mp hBound

theorem roundL2_inner_of_ae {n : ℕ} {a b : Lp ℝ 2 (round n)} {f g : Amb n → ℝ}
    (ha : a =ᵐ[round n] f) (hb : b =ᵐ[round n] g) :
    ⟪a,b⟫_ℝ = ∫ x, f x * g x ∂round n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  rw [hx, hy]
  exact mul_comm _ _

theorem classicalRoundHeat_profile_cont {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (classicalRoundHeatLp f hf _ (hK.2.2.2 f hf)) (Ici (0 : ℝ)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt (n : ℝ))).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |f x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  exact classicalRoundHeatLp_continuousOn hf (hK.2.2.2 f hf) M
    (fun r hr x hx => round_heatKernel_apply_abs_le hK hf.continuous M hBound hr hx)

theorem classicalRoundHeat_profile_apply {n : ℕ} {K : RoundKernel n} (hK : IsRoundHeatKernel K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) :
    let U := classicalRoundHeatLp f hf _ (hK.2.2.2 f hf)
    U t = roundHeatL2 hK ht (U 0) := by
  let U := classicalRoundHeatLp f hf _ (hK.2.2.2 f hf)
  have hU0 : U 0 =ᵐ[round n] f := by
    have hZ : heatApply K 0 f = f := funext fun x => by simp [heatApply]
    simpa only [hZ] using classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) (t := 0) le_rfl
  apply Lp.ext
  exact (classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) ht.le).trans
    ((roundHeatL2_ae hK ht (U 0)).trans (Eventually.of_forall
      (congrFun (heatApply_congr_ae_of_ne_zero K ht.ne' hU0)))).symm

/-- The round L² approximation at time t has squared error at most
twice t times the initial Dirichlet energy. -/
theorem round_heat_dirichlet_step {n : ℕ} (hn : 0 < n) {K : RoundKernel n}
    (hK : IsRoundHeatKernel K) (hLap : RoundHeatJointLaplacian K)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) :
    (∫ x, (f x - heatApply K t f x) ^ 2 ∂round n) ≤
      2 * t * ∫ x, ‖gradS f x‖ ^ 2 ∂round n := by
  let u := fun s => heatApply K s f
  let U := classicalRoundHeatLp f hf u (hK.2.2.2 f hf)
  let V := (memLp_roundSupport (round_support n) (contDiff_lapS hf).continuous).toLp (lapS f)
  let q := fun a => ⟪U a,U 0⟫_ℝ
  let r := fun a => ⟪U a,V⟫_ℝ
  have hRep {a : ℝ} (ha : 0 ≤ a) : U a =ᵐ[round n] u a :=
    classicalRoundHeatLp_ae hf (hK.2.2.2 f hf) ha
  have hF : U 0 =ᵐ[round n] f := by
    have hZ : u 0 = f := funext fun x => by simp [u,heatApply]
    simpa only [hZ] using hRep (a := 0) le_rfl
  have hV : V =ᵐ[round n] lapS f := MemLp.coeFn_toLp _
  have hC : ContinuousOn U (Ici 0) := classicalRoundHeat_profile_cont hK hf
  have hqC : ContinuousOn q (Ici 0) := hC.inner continuousOn_const
  have hrC : ContinuousWithinAt r (Ici 0) 0 := (hC.inner (continuousOn_const (c := V))) 0 le_rfl
  have hDeriv (a : ℝ) (ha : 0 < a) : HasDerivAt q (r a) a := by
    have hData := hK.2.2.2 f hf
    have hD := round_integral_heat_test_derivative hData hf ha
      (round_heat_local_lap_bound u (hLap f hf) ha)
    have hQ : (fun b => ∫ x, u b x * f x ∂round n) =ᶠ[𝓝 a] q := by
      filter_upwards [Ioi_mem_nhds ha] with b hb
      exact (roundL2_inner_of_ae (hRep (le_of_lt hb)) hF).symm
    apply (hD.congr_of_eventuallyEq hQ.symm).congr_deriv
    change (∫ x, lapS (u a) x * f x ∂round n) = ⟪U a,V⟫_ℝ
    rw [roundL2_inner_of_ae (hRep ha.le) hV]
    have hA := round_green hn (hData.2.1 a ha) hf
    have hB := round_green hn hf (hData.2.1 a ha)
    have hh : (∫ x, ⟪gradS (u a) x, gradS f x⟫_ℝ ∂round n) =
        ∫ x, ⟪gradS f x, gradS (u a) x⟫_ℝ ∂round n :=
      integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    simpa only [mul_comm] using neg_injective (hA.symm.trans (hh.trans hB))
  have happly (a : ℝ) (ha : 0 < a) : U a = roundHeatL2 hK ha (U 0) :=
    classicalRoundHeat_profile_apply hK hf ha
  have hHalf (a : ℝ) (ha : 0 < a) : 2 * q (a / 2) ≤ q a + q 0 := by
    let b := a / 2
    have hb : 0 < b := half_pos ha
    have hba : b+b = a := by dsimp [b]; ring
    have hP : U a = roundHeatL2 hK hb (U b) := by
      have hc := roundHeatL2_comp hn hK hLap hb hb
      have he : U (b+b) = roundHeatL2 hK hb (U b) := by
        rw [happly (b+b) (add_pos hb hb), hc, ContinuousLinearMap.comp_apply, happly b hb]
      rwa [hba] at he
    have hqa : q a = ‖U b‖ ^ 2 := by
      unfold q
      rw [hP, roundHeatL2_symmetric hK hb, ← happly b hb, real_inner_self_eq_norm_sq]
    have hq0 : q 0 = ‖U 0‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hh := sq_nonneg ‖U b - U 0‖
    rw [norm_sub_sq_real] at hh
    change 2 * q b ≤ q a + q 0
    rw [hqa,hq0]
    change 2 * ⟪U b,U 0⟫_ℝ ≤ _
    linarith only [hh]
  have hf0 : r 0 = -(∫ x, ‖gradS f x‖ ^ 2 ∂round n) := by
    unfold r
    rw [roundL2_inner_of_ae hF hV]
    have hG := round_green hn hf hf
    simpa only [real_inner_self_eq_norm_sq, neg_eq_iff_eq_neg] using hG.symm
  have hfSlope := slope_floor_of_halving hqC hrC hDeriv hHalf ht
  rw [hf0] at hfSlope
  have hCon : ‖U t‖ ≤ ‖U 0‖ := by
    rw [happly t ht]
    exact ((roundHeatL2 hK ht).le_opNorm (U 0)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (roundHeatL2_contraction hK ht) (norm_nonneg (U 0)))
  have hConSq := pow_le_pow_left₀ (norm_nonneg _) hCon 2
  have hL : (∫ x, (f x - u t x) ^ 2 ∂round n) = ‖U t - U 0‖ ^ 2 := by
    rw [real_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hF,hRep ht.le,Lp.coeFn_sub (U t) (U 0)] with x hx hy hz
    change U 0 x = f x at hx
    change U t x = u t x at hy
    rw [hz, Pi.sub_apply, hx, hy]
    ring
  rw [show heatApply K t f = u t from rfl, hL, norm_sub_sq_real]
  change ‖U t‖ ^ 2 - 2 * q t + ‖U 0‖ ^ 2 ≤ _
  change -(∫ x, ‖gradS f x‖ ^ 2 ∂round n) * t ≤ q t - q 0 at hfSlope
  have hq0 : q 0 = ‖U 0‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [hq0] at hfSlope
  nlinarith only [hfSlope,hConSq]

end YauGap.Geometry
