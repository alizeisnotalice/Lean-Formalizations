module

public import Gap.Endpoint.WeakResidualHeat
public import Gap.Endpoint.ResolventPhysicalLaplacian
public import Gap.Endpoint.FractionalBandPrimitive

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true weak resolvent marker can be applied to a product with
only an L¹ Laplacian, using its weighted L² input to define the shift. -/
theorem actual_weak_second_marker_residual (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s δ t C : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (ht : 0 < t) (hC : 0 ≤ C)
    (W : Lp ℝ 2 (weighted ρ)) {w : Amb n → ℝ} {dw : Amb n → Amb n} {Lw : Amb n → ℝ}
    (hW : W =ᵐ[weighted ρ] w) (hw : BoundedWeakRound w dw Lw 1)
    (hwB : ∀ᵐ y ∂round n, w y ∈ Icc 0 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hLap : positiveHeatPrimitive n t (fun y => |Lw y|) x ≤ ENNReal.ofReal C) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm W
    let e := roundH2Value F-w
    let de := roundH2Gradient F-dw
    (∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1) ∧
      positiveHeatPrimitive n t (fun y => ρ y*(e y)^2/s) x ≤ ENNReal.ofReal (δ*(1/2+C)) ∧
      positiveHeatPrimitive n t (fun y => ‖de y‖^2) x ≤ ENNReal.ofReal (1/2+C) := by
  let τ := weighted ρ
  let d := mul_pos hδ hs
  let F := (weightedGraphShift hn p h.1.continuous d).symm W
  let V := weightedH2Value p F
  let X := weightedH2X p h.1.continuous (δ*s) F
  let U := roundH2Value F
  let LF y := -roundH2D n F y
  have hACτ := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hACω := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hWB : ∀ᵐ y ∂τ, W y ∈ Icc 0 1 := by
    filter_upwards [hW,hACτ hwB] with y hy hb
    exact hy ▸ hb
  obtain ⟨hF,hFB⟩ := actual_resolvent_bounded_laplacian hn p h hs hδ W hWB
  have hUB : ∀ᵐ y ∂round n, U y ∈ Icc 0 1 := hFB.mono fun _ hy => hy.1
  refine ⟨hUB,?_⟩
  have hSmall : ∀ᵐ y ∂round n, |U y-w y| ≤ 1 := (hUB.and hwB).mono fun y hy => abs_le.mpr
    ⟨by linarith only [hy.1.1,hy.2.2],by linarith only [hy.1.2,hy.2.1]⟩
  have hShift : V+X = W :=
    (weightedGraphShift_apply hn p h.1.continuous d F).symm.trans
      ((weightedGraphShift hn p h.1.continuous d).apply_symm_apply W)
  have hPot : ∀ᵐ y ∂round n, V y+X y = W y := hACω.ae_le
    (show ∀ᵐ y ∂τ, V y+X y = W y from (Lp.coeFn_add V X).symm.trans (hShift ▸ EventuallyEq.rfl))
  have hEquation : ∀ᵐ y ∂round n, ρ y*(U y-w y) = δ*s*LF y := by
    filter_upwards [hACω.ae_le (p.volumeToWeighted_ae U),hACω.ae_le hW,hPot,
      weightedH2X_volume_charge p h (δ*s) F] with y hUy hWy hP hCharge
    change V y = U y at hUy
    change ρ y * X y = δ*s*roundH2D n F y at hCharge
    rw [hUy,hWy] at hP
    rw [show U y-w y = -X y by linarith only [hP],mul_neg,hCharge]
    unfold LF
    ring
  have hρ := (memLp_roundSupport (round_support n) h.1.continuous).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y := (round_support n).mono fun y hy => (h.2.2.2 y hy).1.le
  exact weak_round_resolvent_residual_heat hn ht hδ hs hC hρ hρ₀ hF hw hSmall hEquation hx hLap

/-- The second marker's density has the common positive fractional heat
bound. The enlargement and square keep the same fixed source level. -/
theorem actual_weak_second_marker_fractional (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s δ t C₀ : ℝ} {ι : Type*}
    (Q : CommonPhysicalSources hn p h s ι) {c C T r level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    (hδ : 0 < δ) (hC : 0 ≤ C₀) (hLevel : 0 < level)
    (W : Lp ℝ 2 (weighted ρ)) {w ψ : Amb n → ℝ} {dw : Amb n → Amb n} {Lw : Amb n → ℝ}
    (hW : W =ᵐ[weighted ρ] w) (hw : BoundedWeakRound w dw Lw 1)
    (hwB : ∀ᵐ y ∂round n, w y ∈ Icc 0 1)
    (hψ : AEStronglyMeasurable ψ (round n)) (hψB : ∀ᵐ y ∂round n, ψ y ∈ Icc 0 1)
    (hSupport : ∀ᵐ y ∂round n, (w y ≠ 0 ∨ ψ y ≠ 0) →
      y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hLap : positiveHeatPrimitive n t (fun y => |Lw y|) x ≤ ENNReal.ofReal C₀) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ B.hs)).symm W
    positiveHeatPrimitive n (r*t) (fun y => ρ y*(ψ y+(roundH2Value F y)^2)/s) x ≤
      ENNReal.ofReal (2*((2/level)*massConstant C*r^Comparison.gainExponent)+2*(δ*(1/2+C₀))) := by
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ B.hs)).symm W
  let U := roundH2Value F
  let e := U-w
  let D y := ρ y*(ψ y+(U y)^2)/s
  let D₀ y := ρ y*(ψ y+(w y)^2)/s
  let R y := ρ y*(e y)^2/s
  let S := centralBand c C s Q.scale t
  let μ := round n
  obtain ⟨hUB,hRHeat,_⟩ := actual_weak_second_marker_residual hn p h B.hs hδ ht.1 hC
    W hW hw hwB hx hLap
  have hρ : Integrable ρ μ := (memLp_roundSupport (round_support n) h.1.continuous).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hρ₀ : ∀ᵐ y ∂μ, 0 ≤ ρ y := (round_support n).mono fun y hy => (h.2.2.2 y hy).1.le
  have hUM : AEStronglyMeasurable U μ := (Lp.memLp (roundH2Value F)).aestronglyMeasurable
  have hwM := hw.jet.1.aestronglyMeasurable
  have hDfun {v : Amb n → ℝ} (hvM : AEStronglyMeasurable v μ)
      (hvB : ∀ᵐ y ∂μ, v y ∈ Icc 0 1) :
        Integrable (fun y => ρ y*(ψ y+(v y)^2)/s) μ := by
    apply (hρ.mul_bdd (hψ.add (hvM.pow 2)) (c := 2) ?_).div_const s
    filter_upwards [hvB,hψB] with y hv hp
    change ‖ψ y+(v y)^2‖ ≤ 2
    rw [Real.norm_of_nonneg (add_nonneg hp.1 (sq_nonneg _))]
    have hTwo := pow_le_one₀ hv.1 hv.2 (n := 2)
    linarith only [hTwo,hp.2]
  have hDi : Integrable D μ := hDfun hUM hUB
  have hD₀i : Integrable D₀ μ := hDfun hwM hwB
  have hRi : Integrable R μ := by
    apply (hρ.mul_bdd ((hUM.sub hwM).pow 2) (c := 1) ?_).div_const s
    filter_upwards [hUB,hwB] with y hU hw
    have hSmall : |e y| ≤ 1 := abs_le.mpr
      ⟨by change -1 ≤ U y-w y; linarith only [hU.1,hw.2],
        by change U y-w y ≤ 1; linarith only [hU.2,hw.1]⟩
    change ‖(e y)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hSmall
  have hDpos : ∀ᵐ y ∂μ, 0 ≤ D₀ y := (hρ₀.and hψB).mono fun y hy =>
    div_nonneg (mul_nonneg hy.1 (add_nonneg hy.2.1 (sq_nonneg _))) B.hs.le
  have hRpos : ∀ᵐ y ∂μ, 0 ≤ R y := hρ₀.mono fun y hy => div_nonneg (mul_nonneg hy (sq_nonneg _)) B.hs.le
  have hDom : D₀ ≤ᵐ[μ] ((2/level)/s) • commonBandVolumeDensity Q S := by
    filter_upwards [hSupport,hwB,hψB,hρ₀] with y hy hwy hψy hρy
    by_cases hTest : w y ≠ 0 ∨ ψ y ≠ 0
    · obtain ⟨hyS,hyL⟩ := hy hTest
      have hUnit : (w y)^2 ≤ 1 := pow_le_one₀ hwy.1 hwy.2
      have hC' : ψ y+(w y)^2 ≤ (2/level)*Q.weight y := by
        have hTwo : (2/level)*level ≤ (2/level)*Q.weight y :=
          mul_le_mul_of_nonneg_left hyL (by positivity)
        have he : (2/level)*level = 2 := by field_simp
        linarith only [hTwo,he,hUnit,hψy.2]
      have hBound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC' hρy) B.hs.le
      refine hBound.trans_eq ?_
      have hyS' : y ∈ S := hyS
      simp only [Pi.smul_apply,smul_eq_mul,commonBandVolumeDensity,indicator_of_mem hyS']
      ring
    · push Not at hTest
      have hSrc : 0 ≤ commonBandVolumeDensity Q S y := by
        by_cases hyS : y ∈ S
        · rw [commonBandVolumeDensity,indicator_of_mem hyS]
          exact mul_nonneg hρy ((Q.weight_bounded B.hs.le).1 y)
        · rw [commonBandVolumeDensity,indicator_of_notMem hyS]
      rw [show D₀ y = 0 by simp [D₀,hTest.1,hTest.2]]
      exact mul_nonneg (div_nonneg (div_nonneg (by norm_num) hLevel.le) B.hs.le) hSrc
  have hD₀Heat := Q.fractional_band_volume_primitive B ht hr (by positivity : 0 ≤ 2/level) hD₀i hDom hx
  have hRShort : positiveHeatPrimitive n (r*t) R x ≤ ENNReal.ofReal (δ*(1/2+C₀)) := by
    apply (lintegral_mono_set ?_).trans hRHeat
    exact fun y hy => ⟨hy.1,hy.2.trans (mul_le_of_le_one_left ht.1.le hr.2)⟩
  have hMain : D ≤ᵐ[μ] (2:ℝ) • (D₀+R) := by
    filter_upwards [hψB,hρ₀] with y hy hρy
    have hUpper : ψ y+(U y)^2 ≤ 2*(ψ y+(w y)^2+(e y)^2) := by
      unfold e
      change ψ y+(U y)^2 ≤ 2*(ψ y+(w y)^2+(U y-w y)^2)
      nlinarith only [hy.1,sq_nonneg (U y-2*w y)]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper hρy) B.hs.le).trans_eq
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,D₀,R]
    ring
  change positiveHeatPrimitive n (r*t) D x ≤ _
  apply (positiveHeatPrimitive_mono_source hn hx hDi ((hD₀i.add hRi).const_mul 2) hMain).trans
  change positiveHeatPrimitive n (r*t) ((2:ℝ) • (D₀+R)) x ≤ _
  rw [positiveHeatPrimitive_smul n (by norm_num : (0:ℝ) ≤ 2),
    positiveHeatPrimitive_add hn hx hD₀i hRi hDpos hRpos,mul_add]
  rw [ENNReal.ofReal_add (by
    have hP : 0 < C := B.hc.trans_le B.hcc
    have hR := hr.1
    unfold massConstant
    positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact add_le_add (mul_le_mul' le_rfl hD₀Heat) (mul_le_mul' le_rfl hRShort)

end YauGap.Endpoint
