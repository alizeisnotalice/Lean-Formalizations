module

public import Gap.Endpoint.BoundedWeakSquare
public import Gap.Endpoint.PositivePrimitiveAlgebra
public import Gap.Angular.WeakFirstJetLinear

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

theorem BoundedWeakRound.sub_of_bound
    {u v : Amb n → ℝ} {du dv : Amb n → Amb n} {Lu Lv : Amb n → ℝ} {M N B : ℝ}
    (hu : BoundedWeakRound u du Lu M) (hv : BoundedWeakRound v dv Lv N)
    (hB : ∀ᵐ y ∂round n, |u y-v y| ≤ B) :
    BoundedWeakRound (u-v) (du-dv) (Lu-Lv) B := by
  have hJet : VolumeHOne (u-v) (du-dv) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      volumeHOne_add hu.jet (volumeHOne_smul (-1) hv.jet)
  refine ⟨hJet,hu.integrable.sub hv.integrable,hB,fun g hg => ?_⟩
  have hL := (memLp_roundSupport (round_support n) (Geometry.contDiff_lapS hg).continuous).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hG := memLp_roundSupport (round_support n) hg.continuous
  obtain ⟨C,hC⟩ := Moving.norm_ae_bounded_round (round_support n) hg.continuous.continuousOn
  have huL : Integrable (fun y => u y*lapS g y) (round n) := hL.bdd_mul hu.jet.1.aestronglyMeasurable
    (hu.abs_bound.mono fun y hy => Real.norm_eq_abs _ ▸ hy)
  have hvL : Integrable (fun y => v y*lapS g y) (round n) := hL.bdd_mul hv.jet.1.aestronglyMeasurable
    (hv.abs_bound.mono fun y hy => Real.norm_eq_abs _ ▸ hy)
  have hLu : Integrable (fun y => Lu y*g y) (round n) := hu.integrable.mul_bdd hG.aestronglyMeasurable hC
  have hLv : Integrable (fun y => Lv y*g y) (round n) := hv.integrable.mul_bdd hG.aestronglyMeasurable hC
  simp only [Pi.sub_apply,sub_mul,integral_sub huL hvL,integral_sub hLu hLv,hu.weak g hg,hv.weak g hg]

/-- The Laplacian of the true squared resolvent error is used at weak
regularity. Both the density-weighted error square and its volume
Dirichlet density are absorbed without any loss in the short scale. -/
theorem weak_round_resolvent_residual_heat (hn : 0 < n)
    {ρ F w : Amb n → ℝ} {dF dw : Amb n → Amb n} {LF Lw : Amb n → ℝ}
    {t δ s C : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hs : 0 < s) (hC : 0 ≤ C)
    (hρ : Integrable ρ (round n)) (hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y)
    (hF : BoundedWeakRound F dF LF 1) (hw : BoundedWeakRound w dw Lw 1)
    (hSmall : ∀ᵐ y ∂round n, |F y-w y| ≤ 1)
    (hEquation : ∀ᵐ y ∂round n, ρ y*(F y-w y) = δ*s*LF y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hLap : positiveHeatPrimitive n t (fun y => |Lw y|) x ≤ ENNReal.ofReal C) :
    let e := F-w
    let de := dF-dw
    positiveHeatPrimitive n t (fun y => ρ y*(e y)^2/s) x ≤ ENNReal.ofReal (δ*(1/2+C)) ∧
      positiveHeatPrimitive n t (fun y => ‖de y‖^2) x ≤ ENNReal.ofReal (1/2+C) := by
  let e := F-w
  let de := dF-dw
  let Le := LF-Lw
  have he : BoundedWeakRound e de Le 1 := hF.sub_of_bound hw hSmall
  have hd := mul_pos hδ hs
  let ψ y := (e y)^2/2
  let L y := e y*Le y+‖de y‖^2
  let U y := ρ y*(e y)^2/(δ*s)
  let D y := ‖de y‖^2
  let Q := U+D
  have heB : ∀ᵐ y ∂round n, ‖(e y)^2‖ ≤ 1 := he.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hψ : Integrable ψ (round n) := by
    apply ((he.jet.1.integrable_norm_pow (p := 2) (by norm_num)).div_const 2).congr
    exact Eventually.of_forall fun y => by simp [ψ,Real.norm_eq_abs,sq_abs]
  have hD : Integrable D (round n) := he.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hU : Integrable U (round n) := by
    apply ((hρ.mul_bdd (he.jet.1.aestronglyMeasurable.pow 2) heB).div_const (δ*s)).congr
    exact Eventually.of_forall fun _ => rfl
  have hL : Integrable L (round n) :=
    (he.integrable.bdd_mul he.jet.1.aestronglyMeasurable (he.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)).add hD
  have hQ : Integrable Q (round n) := hU.add hD
  have hψ₀ : ∀ᵐ y ∂round n, 0 ≤ ψ y := Eventually.of_forall fun y => by unfold ψ; positivity
  have hψM : ∀ᵐ y ∂round n, ψ y ≤ 1/2 := heB.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hy
    exact div_le_div_of_nonneg_right hy (by norm_num)
  have hU₀ : ∀ᵐ y ∂round n, 0 ≤ U y := hρ₀.mono fun y hy =>
    div_nonneg (mul_nonneg hy (sq_nonneg _)) hd.le
  have hD₀ : ∀ᵐ y ∂round n, 0 ≤ D y := Eventually.of_forall fun _ => sq_nonneg _
  have hQ₀ : ∀ᵐ y ∂round n, 0 ≤ Q y := (hU₀.and hD₀).mono fun _ hy => add_nonneg hy.1 hy.2
  have hSub : ∀ᵐ y ∂round n, Q y ≤ L y+|Lw y| := by
    filter_upwards [hEquation,he.abs_bound] with y hyEq hyBound
    have hLF : LF y = ρ y*e y/(δ*s) := (eq_div_iff hd.ne').mpr (by
      change ρ y*e y = δ*s*LF y at hyEq
      linarith only [hyEq])
    have hErr : e y*Lw y ≤ |Lw y| := by
      calc
        _ ≤ |e y*Lw y| := le_abs_self _
        _ = |e y| * |Lw y| := abs_mul _ _
        _ ≤ |Lw y| := mul_le_of_le_one_left (abs_nonneg _) hyBound
    have hProd : e y*LF y = U y := by rw [hLF]; unfold U; ring
    change U y+D y ≤ e y*(LF y-Lw y)+D y+|Lw y|
    rw [mul_sub,hProd]
    linarith only [hErr]
  have hSquare := he.mul (hn := hn) he (by norm_num) (by norm_num)
  have hWeak (g : Amb n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ y, ψ y*lapS g y ∂round n) = ∫ y, L y*g y ∂round n := by
    calc
      _ = (1/2:ℝ)*(∫ y, (e*e) y*lapS g y ∂round n) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp only [ψ,Pi.mul_apply]; ring)
      _ = (1/2:ℝ)*(∫ y, (Le y*e y+Le y*e y+2*⟪de y,de y⟫_ℝ)*g y ∂round n) := by
        rw [hSquare.weak g hg]
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only [L]; rw [real_inner_self_eq_norm_sq]; ring)
  have hMain := round_heat_weak_absorption hn ht hψ hQ hw.integrable.abs hL hψ₀ hψM hQ₀
    (Eventually.of_forall fun _ => abs_nonneg _) hSub hWeak hx hC hLap
  have hUHeat := (positiveHeatPrimitive_mono_source hn hx hU hQ
    (hD₀.mono fun _ hy => le_add_of_nonneg_right hy)).trans hMain
  have hDHeat := (positiveHeatPrimitive_mono_source hn hx hD hQ
    (hU₀.mono fun _ hy => le_add_of_nonneg_left hy)).trans hMain
  refine ⟨?_,hDHeat⟩
  have hExact : (fun y => ρ y*(e y)^2/s) = δ • U := by
    funext y
    unfold U
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [hδ.ne',hs.ne']
  rw [hExact,positiveHeatPrimitive_smul n hδ.le,ENNReal.ofReal_mul hδ.le]
  exact mul_le_mul' le_rfl hUHeat

end YauGap.Endpoint
