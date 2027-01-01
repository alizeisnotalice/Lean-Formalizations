module

public import Gap.Geometry.HeatTraceActual
public import Gap.Geometry.RoundScalarHeatGradientTime

/-! # Exact heat interpolation for the square of a scalar heat gradient -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 850000 in
theorem round_gradient_heat_interpolation_deriv (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    let u := fun r => heatApply (Heat.kernel n) r f
    HasDerivAt (fun r => heatApply (Heat.kernel n) (T-r) (fun y => ‖gradS (u r) y‖^2) x)
      (-2 * heatApply (Heat.kernel n) (T-s)
        (fun y => ‖gradS (u s) y‖^2 + hsSq (hessS (u s) y)) x) s := by
  let K := Heat.kernel n
  let u := fun r => heatApply K r f
  let v := fun r => heatApply K r (lapS f)
  let E := fun r y => ‖gradS (u r) y‖^2
  let Z := fun r y => 2 * ⟪gradS (v r) y, gradS (u r) y⟫_ℝ
  let F := fun r y => K (T-r) x y * E r y
  let F' := fun r y => -lapS (K (T-r) x) y * E r y + K (T-r) x y * Z r y
  let S := {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)}
  let I := Icc (s/2) ((s+T)/2)
  have hKs := Heat.actual_heat_kernel hn
  have hKj := actual_roundKernelEvolution hn
  have hL := (Heat.heat_solves hn hf).2.1
  have hL' := (Heat.heat_solves hn (contDiff_lapS hf)).2.1
  have hIs : I ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hsi : s ∈ I := mem_of_mem_nhds hIs
  have hI0 (r : ℝ) (hr : r ∈ I) : 0 < r := (half_pos hs).trans_le hr.1
  have hIT (r : ℝ) (hr : r ∈ I) : 0 < T-r := by
    have h := hr.2
    change r ≤ (s+T)/2 at h
    linarith
  have hSS : IsCompact S := by
    simpa only [S, sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hEC : ContinuousOn (Function.uncurry E) (I ×ˢ S) :=
    ((gradS_roundHeatApply_joint_smooth hn hf.continuous).continuousOn.mono
      (fun (p : ℝ × Amb n) (hp : p ∈ I ×ˢ S) =>
        show p ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hI0 _ hp.1,mem_univ _⟩)).norm.pow 2
  have hZC : ContinuousOn (Function.uncurry Z) (I ×ˢ S) := by
    have hu := (gradS_roundHeatApply_joint_smooth hn hf.continuous).continuousOn.mono
      (fun p (hp : p ∈ I ×ˢ S) => show p ∈ Ioi (0:ℝ) ×ˢ univ from ⟨hI0 _ hp.1,mem_univ _⟩)
    have hv := (gradS_roundHeatApply_joint_smooth hn (contDiff_lapS hf).continuous).continuousOn.mono
      (fun p (hp : p ∈ I ×ˢ S) => show p ∈ Ioi (0:ℝ) ×ˢ univ from ⟨hI0 _ hp.1,mem_univ _⟩)
    exact (hv.inner hu).const_mul 2
  let q : ℝ × Amb n → ℝ × Amb n × Amb n := fun p => (T-p.1,x,p.2)
  have hq : Continuous q := (continuous_const.sub continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)
  have hq' : MapsTo q (I ×ˢ S) (Ioi (0:ℝ) ×ˢ (S ×ˢ S)) :=
    fun p hp => ⟨hIT _ hp.1,hx,hp.2⟩
  have hC : ContinuousOn (Function.uncurry F') (I ×ˢ S) := by
    exact ((hKj.2.1.comp hq.continuousOn hq').neg.mul hEC).add
      ((hKj.1.comp hq.continuousOn hq').mul hZC)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hSS).exists_bound_of_continuousOn hC
  have hKc (r : ℝ) (hr : r ∈ I) : ContDiff ℝ ∞ (K (T-r) x) := by
    let i : Amb n → Amb n × Amb n := fun y => (x,y)
    let k : Amb n × Amb n → ℝ := fun p => K (T-r) p.1 p.2
    have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
    have hk : ContDiff ℝ ∞ k := hKs.1 (T-r) (hIT r hr)
    exact ContDiff.comp (g := k) (f := i) hk hi
  have hFs (r : ℝ) (hr : r ∈ I) : Continuous (F r) :=
    (hKc r hr).continuous.mul ((contDiff_gradS (hL r (hI0 r hr))).continuous.norm.pow 2)
  have hFK (r : ℝ) (hr : r ∈ I) : Continuous (F' r) := by
    exact ((contDiff_lapS (hKc r hr)).continuous.neg.mul
      ((contDiff_gradS (hL r (hI0 r hr))).continuous.norm.pow 2)).add
      ((hKc r hr).continuous.mul
        (((contDiff_gradS (hL' r (hI0 r hr))).continuous.inner
          (contDiff_gradS (hL r (hI0 r hr))).continuous).const_mul 2))
  have hFM : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (round n) :=
    (show ∀ᶠ r in 𝓝 s, r ∈ I from hIs).mono fun r hr => (hFs r hr).aestronglyMeasurable
  have hDM : ∀ᵐ y ∂round n, ∀ r ∈ I, HasDerivAt (fun a => F a y) (F' r y) r := by
    filter_upwards [round_support n] with y hy
    intro r hr
    have hk := (hKj.2.2 (T-r) (hIT r hr) x y hx hy).comp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id r))
    have hg := gradS_roundHeatApply_derivative hn hf (hI0 r hr) hy
    have he := hg.norm_sq
    have hd := hk.mul he
    apply hd.congr_deriv
    simp only [F', E, Z, K,u,v, Function.comp_def, zero_sub,mul_neg,mul_one,real_inner_comm]
  have hBd : ∀ᵐ y ∂round n, ∀ r ∈ I, ‖F' r y‖ ≤ B :=
    (round_support n).mono fun y hy r hr => hB (r,y) ⟨hr,hy⟩
  have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hIs hFM
    (round_integrable_of_continuous (hFs s hsi)) (hFK s hsi).aestronglyMeasurable
    hBd (integrable_const B) hDM
  have hFun : (fun r => heatApply K (T-r) (E r) x) =ᶠ[𝓝 s] (fun r => ∫ y, F r y ∂round n) := by
    filter_upwards [hIs] with r hr
    exact ite_eq_right ((hIT r hr).ne')
  have hKd := hKc s hsi
  have hEd : ContDiff ℝ ∞ (E s) := (contDiff_gradS (hL s hs)).norm_sq ℝ
  have hI₁ : Integrable (fun y => -lapS (K (T-s) x) y * E s y) (round n) :=
    round_integrable_of_continuous ((contDiff_lapS hKd).continuous.neg.mul hEd.continuous)
  have hI₂ : Integrable (fun y => K (T-s) x y * Z s y) (round n) :=
    round_integrable_of_continuous (hKd.continuous.mul
    (((contDiff_gradS (hL' s hs)).continuous.inner (contDiff_gradS (hL s hs)).continuous).const_mul 2))
  have hI₃ : Integrable (fun y => -(K (T-s) x y * lapS (E s) y)) (round n) :=
    round_integrable_of_continuous (hKd.continuous.mul (contDiff_lapS hEd).continuous).neg
  have hMove (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      -lapS (E s) y + Z s y = -2*(E s y + hsSq (hessS (u s) y)) := by
    have hEq : gradS (v s) y = gradS (lapS (u s)) y :=
      (gradS_eqOn_round hn (contDiff_lapS (hL s hs)) (hL' s hs)
        (fun _ hz => lapS_roundHeatApply_eq hn hf hs hz) hy).symm
    rw [pointwise_round_bochner hn (hL s hs) hy]
    change -(2 * ⟪gradS (lapS (u s)) y,gradS (u s) y⟫_ℝ + 2*E s y +
      2*hsSq (hessS (u s) y)) + 2*⟪gradS (v s) y,gradS (u s) y⟫_ℝ = _
    rw [hEq]
    ring
  apply (hDiff.2.congr_of_eventuallyEq hFun).congr_deriv
  change (∫ y, -lapS (K (T-s) x) y * E s y + K (T-s) x y * Z s y ∂round n) =
    -2 * heatApply K (T-s) (fun y => E s y + hsSq (hessS (u s) y)) x
  rw [integral_add hI₁ hI₂]
  have hPart : (∫ y, -lapS (K (T-s) x) y * E s y ∂round n) =
      ∫ y, -(K (T-s) x y * lapS (E s) y) ∂round n := by
    simp only [neg_mul,integral_neg,round_lap_pair_symm hn hKd hEd]
  rw [hPart, ← integral_add hI₃ hI₂, heatApply, ite_eq_right ((sub_pos.mpr hsT).ne'), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [round_support n] with y hy
  calc
    _ = K (T-s) x y * (-lapS (E s) y + Z s y) := by ring
    _ = _ := by rw [hMove y hy]; ring

end YauGap.Geometry
