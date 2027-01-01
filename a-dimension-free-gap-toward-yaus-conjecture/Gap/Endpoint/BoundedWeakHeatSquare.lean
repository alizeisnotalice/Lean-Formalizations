module

public import Gap.Endpoint.BoundedWeakSquare

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- Positive heat absorption for a product of two bounded weak
profiles. The cutoff may itself have only an integrable Laplacian.
This permits successive localization in the original variables. -/
theorem bounded_weak_heat_square (hn : 0 < n)
    {ζ z : Amb n → ℝ} {dζ dz : Amb n → Amb n} {Lζ Lz : Amb n → ℝ}
    {t N C E : ℝ} (ht : 0 < t) (hN : 0 ≤ N) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hζ : BoundedWeakRound ζ dζ Lζ 1) (hz : BoundedWeakRound z dz Lz N)
    (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y) (hz₀ : ∀ᵐ y ∂round n, 0 ≤ z y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hSource : positiveHeatPrimitive n t (fun y => 4*(ζ y)^2*z y*max (-Lz y) 0) x ≤ ENNReal.ofReal C)
    (hCut : positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal E) :
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|Lz y|) x ≤
      ENNReal.ofReal (N^2+C+N^2*E) := by
  let μ := round n
  let ψ y := (ζ y)^2*(z y)^2
  let Q y := (ζ y)^2*‖dz y‖^2+2*(ζ y)^2*z y*|Lz y|
  let P y := 4*(ζ y)^2*z y*max (-Lz y) 0
  let W y := 2*|Lζ y|+14*‖dζ y‖^2
  let R := P+(N^2) • W
  let L y := 2*(ζ y)^2*z y*Lz y+2*(ζ y)^2*‖dz y‖^2+
    2*ζ y*(z y)^2*Lζ y+2*(z y)^2*‖dζ y‖^2+8*ζ y*z y*⟪dζ y,dz y⟫_ℝ
  obtain ⟨hL,hWeak⟩ := hζ.mul_square (hn := hn) hz (by norm_num) hN
  have hζ₂ : ∀ᵐ y ∂μ, ‖(ζ y)^2‖ ≤ 1 := hζ.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hzB : ∀ᵐ y ∂μ, z y ≤ N := hz.abs_bound.mono fun y hy => (le_abs_self _).trans hy
  have hζB : ∀ᵐ y ∂μ, ζ y ≤ 1 := hζ.abs_bound.mono fun y hy => (le_abs_self _).trans hy
  have hζm := hζ.jet.1.aestronglyMeasurable
  have hzm := hz.jet.1.aestronglyMeasurable
  have hψ : Integrable ψ μ := by
    apply (hz.jet.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul (hζm.pow 2) hζ₂ |>.congr
    exact Eventually.of_forall fun y => by simp only [ψ,Pi.pow_apply,Real.norm_eq_abs,sq_abs]
  have hMax : Integrable (fun y => max (-Lz y) 0) μ := by
    apply hz.integrable.abs.mono'
      ((continuous_id.neg.max continuous_const).comp_aestronglyMeasurable hz.integrable.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hzMax := hMax.bdd_mul hzm (hz.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
  have hP : Integrable P μ := by
    apply ((hzMax.bdd_mul (hζm.pow 2) hζ₂).const_mul 4).congr
    exact Eventually.of_forall fun y => by simp only [P,Pi.pow_apply]; ring
  have hW : Integrable W μ := (hζ.integrable.abs.const_mul 2).add
    ((hζ.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)).const_mul 14)
  have hNW : Integrable ((N^2) • W) μ := hW.const_mul (N^2)
  have hR : Integrable R μ := hP.add hNW
  have hZL := hz.integrable.abs.bdd_mul hzm (hz.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
  have hQ : Integrable Q μ := by
    apply (((hz.jet.2.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul (hζm.pow 2) hζ₂).add
      ((hZL.bdd_mul (hζm.pow 2) hζ₂).const_mul 2)).congr
    exact Eventually.of_forall fun y => by simp only [Pi.add_apply,Pi.pow_apply,Q]; ring
  have hψ₀ : ∀ᵐ y ∂μ, 0 ≤ ψ y := Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hψM : ψ ≤ᵐ[μ] (fun _ => N^2) := by
    filter_upwards [hζ₂,hzB,hz₀] with y hζy hy hZy
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hζy
    exact (mul_le_of_le_one_left (sq_nonneg (z y)) hζy).trans (pow_le_pow_left₀ hZy hy 2)
  have hQ₀ : ∀ᵐ y ∂μ, 0 ≤ Q y := hz₀.mono fun y hy =>
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) hy) (abs_nonneg _))
  have hP₀ : ∀ᵐ y ∂μ, 0 ≤ P y := hz₀.mono fun y hy =>
    mul_nonneg (mul_nonneg (by positivity) hy) (le_max_right _ _)
  have hW₀ : ∀ᵐ y ∂μ, 0 ≤ W y := Eventually.of_forall fun y => by unfold W; positivity
  have hNW₀ : ∀ᵐ y ∂μ, 0 ≤ ((N^2) • W) y :=
    hW₀.mono fun y hy => mul_nonneg (sq_nonneg N) hy
  have hR₀ : ∀ᵐ y ∂μ, 0 ≤ R y := (hP₀.and hNW₀).mono fun y hy => add_nonneg hy.1 hy.2
  have hSub : Q ≤ᵐ[μ] L+R := by
    filter_upwards [hz₀,hzB,hζ₀,hζB] with y hZy hZb hCy hCb
    have hh := weak_cutoff_abs_laplacian_pointwise (dz y) (dζ y) hZy hCy (rfl : L y = _)
    have hWb : 2*ζ y*(z y)^2*|Lζ y|+14*(z y)^2*‖dζ y‖^2 ≤ (z y)^2*W y := by
      have hb := mul_le_mul_of_nonneg_right hCb (show 0 ≤ 2*(z y)^2*|Lζ y| by positivity)
      unfold W
      nlinarith only [hb]
    have hM := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZy hZb 2)
      (show 0 ≤ W y by unfold W; positivity)
    change Q y ≤ L y + P y + 2*ζ y*(z y)^2*|Lζ y|+14*(z y)^2*‖dζ y‖^2 at hh
    change Q y ≤ L y + (P y+N^2*W y)
    linarith only [hh,hWb,hM]
  have hRHeat : positiveHeatPrimitive n t R x ≤ ENNReal.ofReal (C+N^2*E) := by
    change positiveHeatPrimitive n t (P+N^2 • W) x ≤ _
    rw [positiveHeatPrimitive_add hn hx hP hNW hP₀ hNW₀,
      positiveHeatPrimitive_smul n (sq_nonneg N),ENNReal.ofReal_add hC (mul_nonneg (sq_nonneg N) hE),
      ENNReal.ofReal_mul (sq_nonneg N)]
    exact add_le_add hSource (mul_le_mul' le_rfl hCut)
  rw [add_assoc]
  exact round_heat_weak_absorption hn ht hψ hQ hR hL hψ₀ hψM hQ₀ hR₀ hSub hWeak hx
    (add_nonneg hC (mul_nonneg (sq_nonneg N) hE)) hRHeat

end YauGap.Endpoint
