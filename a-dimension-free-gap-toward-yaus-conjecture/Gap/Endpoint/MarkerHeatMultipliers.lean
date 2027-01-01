module

public import Gap.Endpoint.MarkerCutoffMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- A positive heat extension of the residual square budget to the
unregularized and regularized first jets. -/
theorem marker_first_jet_heat_bound (hn : 0 < n) {a b : Amb n → Amb n}
    (ha : MemLp a 2 (round n)) (hb : MemLp b 2 (round n))
    {t B D : ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hOld : positiveHeatPrimitive n t (fun y => ‖b y‖^2) x ≤ ENNReal.ofReal B)
    (hNew : positiveHeatPrimitive n t (fun y => ‖a y-b y‖^2) x ≤ ENNReal.ofReal D) :
    positiveHeatPrimitive n t (fun y => ‖a y‖^2) x ≤ ENNReal.ofReal (2*(B+D)) := by
  let U y := ‖b y‖^2
  let V y := ‖a y-b y‖^2
  let Q y := ‖a y‖^2
  have hU : Integrable U (round n) := hb.integrable_norm_pow (p := 2) (by norm_num)
  have hV : Integrable V (round n) := (ha.sub hb).integrable_norm_pow (p := 2) (by norm_num)
  have hQ : Integrable Q (round n) := ha.integrable_norm_pow (p := 2) (by norm_num)
  have hDom : Q ≤ᵐ[round n] (2:ℝ) • (U+V) := Eventually.of_forall fun y => by
    have he : a y = (a y-b y)+b y := by abel
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a y-b y) (b y)) 2
    change ‖a y‖^2 ≤ 2*(‖b y‖^2+‖a y-b y‖^2)
    have h' : ‖a y‖^2 ≤ (‖a y-b y‖+‖b y‖)^2 :=
      (congrArg (fun z : Amb n => ‖z‖^2) he).le.trans h
    nlinarith only [h',sq_nonneg (‖a y-b y‖-‖b y‖)]
  apply (positiveHeatPrimitive_mono_source hn hx hQ ((hU.add hV).const_mul 2) hDom).trans
  change positiveHeatPrimitive n t ((2:ℝ) • (U+V)) x ≤ _
  rw [positiveHeatPrimitive_smul n (by norm_num : (0:ℝ) ≤ 2),
    positiveHeatPrimitive_add hn hx hU hV (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_add hB hD]
  exact mul_le_mul' le_rfl (add_le_add hOld hNew)

/-- The positive heat bound on the enlarged marker controls its
square component by monotonicity of the actual kernel. -/
theorem marker_density_square_heat_bound (hn : 0 < n)
    {ρ ψ f : Amb n → ℝ} (hρ : Continuous ρ)
    (hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y)
    (hψ : AEStronglyMeasurable ψ (round n)) (hψB : ∀ᵐ y ∂round n, ψ y ∈ Icc 0 1)
    (hf : AEStronglyMeasurable f (round n)) (hfB : ∀ᵐ y ∂round n, f y ∈ Icc 0 1)
    {t s : ℝ} (hs : 0 < s) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    positiveHeatPrimitive n t (fun y => ρ y*(f y)^2/s) x ≤
      positiveHeatPrimitive n t (fun y => ρ y*(ψ y+(f y)^2)/s) x := by
  have hρi := (memLp_roundSupport (round_support n) hρ).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hfSq : ∀ᵐ y ∂round n, ‖(f^2) y‖ ≤ 1 := hfB.mono fun y hy => by
    change ‖(f y)^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hy.1 hy.2
  have hψSq : ∀ᵐ y ∂round n, ‖(ψ+f^2) y‖ ≤ 2 := by
    filter_upwards [hfB,hψB] with y hfy hψy
    change ‖ψ y+(f y)^2‖ ≤ 2
    rw [Real.norm_of_nonneg (add_nonneg hψy.1 (sq_nonneg _))]
    have hf2 := pow_le_one₀ hfy.1 hfy.2 (n := 2)
    linarith only [hψy.2,hf2]
  exact positiveHeatPrimitive_mono_source hn hx
    ((hρi.mul_bdd (hf.pow 2) hfSq).div_const s)
    ((hρi.mul_bdd (hψ.add (hf.pow 2)) hψSq).div_const s)
    ((hρ₀.and hψB).mono fun y hy => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy.2.1) hy.1) hs.le)

end YauGap.Endpoint
