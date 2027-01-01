module

public import Gap.Endpoint.WeakPositiveTrace
public import Gap.Angular.WeakGraphCaccioppoli

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- The scalar cutoff multiplier in (P:20) for weak graph resolvents.
The two multiplier sources are genuine integrable round densities. -/
theorem actual_round_weak_cutoff_multiplier {n : ℕ} (hn : 0 < n)
    {ρ ζ Y : Amb n → ℝ} {dζ : Amb n → Amb n} (hρ : Continuous ρ)
    {s t M D Hmass Hgrad : ℝ} (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x) (hζ : VolumeHOne ζ dζ)
    (hζB : ∀ᵐ x ∂round n, |ζ x| ≤ 1) (hY : ContDiff ℝ ∞ Y)
    (J : RoundDomain n) (hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ M)
    (hLap : ∀ᵐ x ∂round n, ζ x ≠ 0 → |roundH2D n J x| ≤ D*ρ x/s)
    (hρHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ρ y*(ζ y)^2) x ≤
      ENNReal.ofReal (s*Hmass))
    (hζHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t (fun y => ‖dζ y‖^2) x ≤
      ENNReal.ofReal Hgrad) :
    (∫ x, (ζ x)^2*‖roundH2Gradient J x‖^2*(Y x)^2 ∂round n) ≤
      (2*M*D*(Hmass/(1-Real.exp (-1)))+
        8*M^2*(Hgrad/(1-Real.exp (-1))+1)) *
        ∫ x, t⁻¹*(Y x)^2+‖gradS Y x‖^2 ∂round n := by
  let μ := round n
  let q := ζ*Y
  let dq x := Y x • dζ x+ζ x • gradS Y x
  let U := roundH2Value J
  let V := roundH2Gradient J
  let L := roundH2D n J
  let F x := ρ x*(ζ x)^2
  let W x := ‖dζ x‖^2
  let G x := ‖gradS Y x‖^2
  let β := 1-Real.exp (-1)
  let E := ∫ x, t⁻¹*(Y x)^2+G x ∂μ
  obtain ⟨UY,hUY⟩ := norm_ae_bounded_round (round_support n) hY.continuous.continuousOn
  have hUY₀ : 0 ≤ UY := by obtain ⟨y,hy⟩ := hUY.exists; exact (norm_nonneg _).trans hy
  have hq := volumeHOne_mul_smooth hζ hY
  have hqB : ∀ᵐ x ∂μ, |q x| ≤ UY := by
    filter_upwards [hζB,hUY] with x hx hy
    change |ζ x*Y x| ≤ UY
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (Real.norm_eq_abs _ ▸ hy)
  have hh := round_caccioppoli_bounded_graph hn J hq hM hUY₀ hJ hqB
  have hF : Integrable F μ := by
    apply ((memLp_roundSupport (round_support n) hρ).integrable (by norm_num)).mul_bdd
      (hζ.1.aestronglyMeasurable.pow 2) (c := 1)
    exact hζB.mono fun y hy => by
      rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hy
  have hF₀ : ∀ᵐ x ∂μ, 0 ≤ F x := hρ₀.mono fun _ hx => mul_nonneg hx (sq_nonneg _)
  have hW : Integrable W μ := hζ.2.1.integrable_norm_pow (p := 2) (by norm_num)
  have hW₀ : ∀ᵐ x ∂μ, 0 ≤ W x := Eventually.of_forall fun _ => sq_nonneg _
  have hG₂ : MemLp (gradS Y) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS hY).continuous
  have hG : Integrable G μ := hG₂.integrable_norm_pow (p := 2) (by norm_num)
  obtain ⟨Q,hQ⟩ := norm_ae_bounded_round (round_support n) ((hY.continuous).pow 2).continuousOn
  have hFY : Integrable (fun y => F y*Y y^2) μ := hF.mul_bdd
    (hY.continuous.pow 2).aestronglyMeasurable hQ
  have hWY : Integrable (fun y => W y*Y y^2) μ := hW.mul_bdd
    (hY.continuous.pow 2).aestronglyMeasurable hQ
  have hY₂ : MemLp Y 2 μ := memLp_roundSupport (round_support n) hY.continuous
  have hYsq : Integrable (fun y => Y y^2) μ := (hY₂.integrable_norm_pow (p := 2) (by norm_num)).congr
      (Eventually.of_forall fun _ => by simp only [Real.norm_eq_abs,sq_abs])
  have hE : (∫ x, G x ∂μ) ≤ E := integral_mono_ae hG ((hYsq.const_mul t⁻¹).add hG)
    (Eventually.of_forall fun y => le_add_of_nonneg_left (by positivity))
  have hUL : Integrable (fun x => L x*U x*(q x)^2) μ := by
    have hLU := ((Lp.memLp L).integrable (by norm_num)).mul_bdd (Lp.aestronglyMeasurable U)
      (hJ.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
    exact hLU.mul_bdd (hq.1.aestronglyMeasurable.pow 2) (hqB.mono fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy _)
  have hUQ : Integrable (fun x => (U x)^2*‖dq x‖^2) μ :=
    (hq.2.1.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul (Lp.aestronglyMeasurable U |>.pow 2)
      (hJ.mono fun y hy => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy _)
  have hLU : (∫ x, L x*U x*(q x)^2 ∂μ) ≤ (M*D/s)*(∫ x,F x*Y x^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hUL (hFY.const_mul _)
    filter_upwards [hJ,hLap,hρ₀] with x hJU hxLap hρx
    have hu : |U x| ≤ M := hJU
    change L x*U x*(q x)^2 ≤ (M*D/s)*(F x*Y x^2)
    by_cases hxq : ζ x = 0
    · simp [q,F,hxq]
    have hSource : L x*U x ≤ (D*ρ x/s)*M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hxLap hxq) hu (abs_nonneg _) (by positivity))
    have hSource' := mul_le_mul_of_nonneg_right hSource (sq_nonneg (q x))
    exact hSource'.trans_eq (by simp only [F,q,Pi.mul_apply]; ring)
  have hdq : (∫ x,(U x)^2*‖dq x‖^2 ∂μ) ≤
      2*M^2*((∫ x,W x*Y x^2 ∂μ)+∫ x,G x ∂μ) := by
    rw [← integral_add hWY hG,← integral_const_mul]
    apply integral_mono_ae hUQ ((hWY.add hG).const_mul _)
    filter_upwards [hJ,hζB] with y hJU hζy
    have hu := pow_le_pow_left₀ (abs_nonneg _) hJU 2
    rw [sq_abs] at hu
    have hζ₂ := pow_le_pow_left₀ (abs_nonneg _) hζy 2
    rw [sq_abs,one_pow] at hζ₂
    have ht := norm_add_le (Y y • dζ y) (ζ y • gradS Y y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hsq' : ‖dq y‖^2 ≤ 2*(Y y)^2*W y+2*G y := by
      simp only [norm_smul,Real.norm_eq_abs] at hsq
      have hXY := sq_nonneg (|Y y| * ‖dζ y‖ - |ζ y| * ‖gradS Y y‖)
      have hS : (|Y y| * ‖dζ y‖ + |ζ y| * ‖gradS Y y‖)^2 ≤
          2*(|Y y| * ‖dζ y‖)^2+2*(|ζ y| * ‖gradS Y y‖)^2 := by nlinarith only [hXY]
      simp only [mul_pow,sq_abs] at hS
      change ‖dq y‖^2 ≤ _ at hsq
      simp only [W,G]
      nlinarith only [hsq.trans hS,mul_le_of_le_one_left (sq_nonneg ‖gradS Y y‖) hζ₂]
    change (U y)^2*‖dq y‖^2 ≤ 2*M^2*(W y*Y y^2+G y)
    exact ((mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq' (sq_nonneg M))).trans_eq (by ring)
  have hp := round_positive_trace_integrable hn hF hF₀ hY ht (mul_nonneg hs.le hMass) hρHeat
  have hq' := round_positive_trace_integrable hn hW hW₀ hY ht hGrad hζHeat
  have hb : (M*D/s) * ((s*Hmass)/β*E) = M*D*(Hmass/β)*E := by
    field_simp [hs.ne']
  have hL := hLU.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ M*D/s))
  rw [hb] at hL
  have hQ₂ := hdq.trans (mul_le_mul_of_nonneg_left (add_le_add hq' hE) (by positivity : 0 ≤ 2*M^2))
  have hQ₃ : (∫ x, (ζ x)^2*‖V x‖^2*(Y x)^2 ∂μ) = ∫ x,(q x)^2*‖V x‖^2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => by simp only [q,Pi.mul_apply]; ring)
  rw [hQ₃]
  change _ ≤ (2*M*D*(Hmass/β)+8*M^2*(Hgrad/β+1))*E
  nlinarith only [hh,hL,hQ₂]

end YauGap.Endpoint
