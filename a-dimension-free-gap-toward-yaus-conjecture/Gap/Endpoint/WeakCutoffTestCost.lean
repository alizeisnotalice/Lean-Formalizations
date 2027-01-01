module

public import Gap.Endpoint.WeakPositiveTrace
public import Gap.Angular.WeakHOneProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Geometry Moving Selection
open scoped ContDiff ENNReal

/-- The test (q=ζY) consumes two positive heat budgets, including
the actual weak first derivative of the cutoff. -/
theorem round_weak_cutoff_test_cost {n : ℕ} (hn : 0 < n)
    {ρ ζ Y : Amb n → ℝ} {dζ : Amb n → Amb n} (hρ : Continuous ρ)
    {s t Hmass Hgrad : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hζ : VolumeHOne ζ dζ)
    (hζB : ∀ᵐ x ∂round n, |ζ x| ≤ 1) (hY : ContDiff ℝ ∞ Y)
    (hρHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(ζ y)^2) x ≤
      ENNReal.ofReal (s*Hmass))
    (hζHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ‖dζ y‖^2) x ≤
      ENNReal.ofReal Hgrad) :
    let q := ζ*Y
    let dq x := Y x • dζ x+ζ x • gradS Y x
    let β := 1-Real.exp (-1)
    let E := ∫ x, t⁻¹*(Y x)^2+‖gradS Y x‖^2 ∂round n
    VolumeHOne q dq ∧ (∃ N ≥ 0, ∀ᵐ x ∂round n, |q x| ≤ N) ∧
    (∫ x, ρ x*q x^2/s ∂round n) ≤ (Hmass/β)*E ∧
    (∫ x, ‖dq x‖^2 ∂round n) ≤ 2*(Hgrad/β+1)*E := by
  let μ := round n
  let q := ζ*Y
  let dq x := Y x • dζ x+ζ x • gradS Y x
  let F x := ρ x*(ζ x)^2
  let W x := ‖dζ x‖^2
  let G x := ‖gradS Y x‖^2
  let β := 1-Real.exp (-1)
  let E := ∫ x, t⁻¹*(Y x)^2+G x ∂μ
  have hq := volumeHOne_mul_smooth hζ hY
  obtain ⟨UY,hUY⟩ := norm_ae_bounded_round (round_support n) hY.continuous.continuousOn
  have hUY₀ : 0 ≤ UY := by obtain ⟨y,hy⟩ := hUY.exists; exact (norm_nonneg _).trans hy
  have hqB : ∀ᵐ x ∂μ, |q x| ≤ UY := by
    filter_upwards [hζB,hUY] with x hx hy
    change |ζ x * Y x| ≤ UY
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
      (by simpa only [one_mul,Real.norm_eq_abs] using hy)
  have hF : Integrable F μ := by
    apply ((memLp_roundSupport (round_support n) hρ).integrable (by norm_num)).mul_bdd
      (hζ.1.aestronglyMeasurable.pow 2) (c := 1)
    exact hζB.mono fun y hy => by
      change ‖(ζ y)^2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hy
  have hF₀ : ∀ᵐ x ∂μ, 0 ≤ F x := hρ₀.mono fun _ hx => mul_nonneg hx (sq_nonneg _)
  have hW : Integrable W μ := hζ.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hW₀ : ∀ᵐ x ∂μ, 0 ≤ W x := Eventually.of_forall fun _ => sq_nonneg _
  have hG₂ : MemLp (gradS Y) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS hY).continuous
  have hG : Integrable G μ := hG₂.integrable_norm_pow (p := 2) (by norm_num)
  obtain ⟨Z,hZ⟩ := norm_ae_bounded_round (round_support n) (hY.continuous.pow 2).continuousOn
  have hWY : Integrable (fun y => W y*Y y^2) μ := hW.mul_bdd
    (hY.continuous.pow 2).aestronglyMeasurable hZ
  have hY₂ : MemLp Y 2 μ := memLp_roundSupport (round_support n) hY.continuous
  have hYsq : Integrable (fun y => Y y^2) μ := (hY₂.integrable_norm_pow (p := 2) (by norm_num)).congr
      (Eventually.of_forall fun _ => by simp only [Real.norm_eq_abs,sq_abs])
  have hE : (∫ x,G x ∂μ) ≤ E := integral_mono_ae hG ((hYsq.const_mul t⁻¹).add hG)
    (Eventually.of_forall fun y => le_add_of_nonneg_left (by positivity))
  have hdq : (∫ x, ‖dq x‖^2 ∂μ) ≤ 2*((∫ x,W x*Y x^2 ∂μ)+∫ x,G x ∂μ) := by
    rw [← integral_add hWY hG,← integral_const_mul]
    apply integral_mono_ae (hq.2.1.integrable_norm_pow (p := 2) (by norm_num))
      ((hWY.add hG).const_mul _)
    filter_upwards [hζB] with y hy
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (Y y • dζ y) (ζ y • gradS Y y)) 2
    have hζy := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,one_pow] at hζy
    simp only [norm_smul,Real.norm_eq_abs] at hh
    have hSq : (|Y y| *‖dζ y‖+|ζ y| *‖gradS Y y‖)^2 ≤
        2*(|Y y| *‖dζ y‖)^2+2*(|ζ y| *‖gradS Y y‖)^2 := by
      nlinarith only [sq_nonneg (|Y y| *‖dζ y‖ - |ζ y| *‖gradS Y y‖)]
    simp only [mul_pow,sq_abs] at hSq
    change ‖dq y‖^2 ≤ 2*(W y * Y y^2+G y)
    simp only [W,G]
    nlinarith only [hh.trans hSq,mul_le_mul_of_nonneg_right hζy (sq_nonneg ‖gradS Y y‖)]
  have hπ := round_positive_trace_integrable hn hF hF₀ hY ht (mul_nonneg hs.le hMass) hρHeat
  have hγ := round_positive_trace_integrable hn hW hW₀ hY ht hGrad hζHeat
  refine ⟨hq,⟨UY,hUY₀,hqB⟩,?_,?_⟩
  · have hId : (∫ x,ρ x*q x^2/s ∂μ) = (∫ x,F x*Y x^2 ∂μ)/s := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [q,F,Pi.mul_apply]; ring)
    rw [hId]
    apply (div_le_div_of_nonneg_right hπ hs.le).trans_eq
    change ((s*Hmass)/β*E)/s = (Hmass/β)*E
    field_simp [hs.ne']
  · change (∫ x,‖dq x‖^2 ∂μ) ≤ 2*(Hgrad/β+1)*E
    linarith only [hdq,hγ,hE]

end YauGap.Endpoint
