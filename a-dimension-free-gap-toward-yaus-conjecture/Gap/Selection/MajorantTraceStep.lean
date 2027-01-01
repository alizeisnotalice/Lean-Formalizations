module

public import Gap.Selection.HeatMajorantNorm
public import Gap.Geometry.HeatTraceKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The law (w\tau), with finite positive mass and the original spherical support. -/
def majorantLaw (ρ w : Amb n → ℝ) : Measure (Amb n) :=
  (weighted ρ).withDensity (fun x => ENNReal.ofReal (w x))

theorem majorantLaw_finite (hPair : SmoothPair ρ A) {w : Amb n → ℝ} (hw : Continuous w) :
    IsFiniteMeasure (majorantLaw ρ w) :=
  isFiniteMeasure_withDensity_ofReal (hPair.2.2.1.integrable hw).2

theorem majorantLaw_support (hPair : SmoothPair ρ A) {w : Amb n → ℝ} :
    ∀ᵐ x ∂majorantLaw ρ w, ‖x‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le hPair.2.2.1.2.1

theorem majorantLaw_integral {w : Amb n → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (f : Amb n → ℝ) :
    (∫ x, f x ∂majorantLaw ρ w) = ∫ x, w x*f x ∂weighted ρ := by
  unfold majorantLaw
  rw [integral_withDensity_eq_integral_toReal_smul (hw.measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]

theorem majorantLaw_density {w : Amb n → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (t : ℝ) (x : Amb n) :
    firstVariationDensity (majorantLaw ρ w) t x =
      weightedHeatDensity (kernel n) (weighted ρ) w t x := by
  unfold firstVariationDensity weightedHeatDensity
  rw [majorantLaw_integral hw hw₀]
  simp_rw [mul_comm]

theorem finiteLaw_heat_square_le_density {ν : Measure (Amb n)} [IsFiniteMeasure ν]
    (hn : 0 < n) (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, heatApply (kernel n) t f x ^ 2 ∂ν) ≤
      ∫ x, firstVariationDensity ν t x * f x ^ 2 ∂round n := by
  let hK := actual_heat_kernel hn
  let d := firstVariationDensity ν t
  let g := fun x => f x ^ 2
  have hg : ContDiff ℝ ∞ g := hf.pow 2
  have hJ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      heatApply (kernel n) t f x ^ 2 ≤ heatApply (kernel n) t g x := by
    simp only [heatApply, ite_eq_right ht.ne']
    have hk := (kernel_slice hn ht x).continuous
    let hμ := Smoothing.round_param n
    exact weighted_square_jensen (hμ.integrable hk)
      ((round_support n).mono fun y hy => (kernel_positive hn ht hx hy).le)
      (kernel_mass hn ht hx) (hμ.integrable (hk.mul hf.continuous))
      (hμ.integrable (hk.mul hg.continuous))
  have h1 := (finite_round_param hν).integrable (((hK.2.2.2 f hf).2.1 t ht).continuous.pow 2)
  have h2 := (finite_round_param hν).integrable ((hK.2.2.2 g hg).2.1 t ht).continuous
  calc
    _ ≤ ∫ x, heatApply (kernel n) t g x ∂ν := integral_mono_ae h1 h2 (hν.mono hJ)
    _ = ∫ x, g x*d x ∂round n := (firstVariationDensity_duality hn hν ht hg.continuous).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x => mul_comm (g x) (d x))

theorem heat_majorant_holder {f W : Amb n → ℝ} (hf : Continuous f) (hW : Continuous W)
    (hf₂ : ∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ 2)
    (hW₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ W x) {p : ℝ} (hp : 3 ≤ p) :
    (∫ x, W x * f x ^ 2 ∂round n) ≤
      heatRealPNorm n p W * (4*(∫ x, f x^2 ∂round n)^(1-1/p : ℝ)) := by
  let q := p/(p-1)
  have hp₀ : 1 < p := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp₀).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hqinverse : q⁻¹ = 1-1/p := by
    unfold q
    field_simp
  let u := fun x => f x ^ 2
  have hu : Continuous u := hf.pow 2
  have hu₀ : ∀ x, 0 ≤ u x := fun _ => sq_nonneg _
  let U := ∫ x, u x ∂round n
  have hU : 0 ≤ U := integral_nonneg hu₀
  have hbound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : u x ≤ 4 := by
    calc
      u x = |f x|^2 := (sq_abs _).symm
      _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (hf₂ x hx) 2
      _ = 4 := by norm_num
  have hqPower : (∫ x, u x ^ q ∂round n) ≤ (4:ℝ)^(q-1) * U := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((Smoothing.round_param n).integrable (hu.rpow_const (fun x =>
      Or.inr (by linarith : 0 ≤ q)))) (((Smoothing.round_param n).integrable hu).const_mul _)
    filter_upwards [round_support n] with x hx
    change u x ^ q ≤ (4:ℝ)^(q-1) * u x
    have he : u x ^ q = u x * u x ^ (q-1) := by
      calc
        _ = u x ^ (1+(q-1)) := congrArg (fun y : ℝ => u x ^ y) (by ring)
        _ = _ := by
          rw [Real.rpow_add_of_nonneg (hu₀ x) (by norm_num) (by linarith : 0 ≤ q-1),
            Real.rpow_one]
    rw [he, mul_comm (u x)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hu₀ x) (hbound x hx)
      (by linarith : 0 ≤ q-1)) (hu₀ x)
  have hPos : 0 ≤ ∫ x, u x ^ q ∂round n := integral_nonneg fun x => Real.rpow_nonneg (hu₀ x) q
  have hb : (∫ x, u x ^ q ∂round n)^(q⁻¹) ≤ 4*U^(q⁻¹) := by
    have hr := Real.rpow_le_rpow hPos hqPower (inv_nonneg.mpr (by linarith : 0 ≤ q))
    rw [Real.mul_rpow (by positivity) hU, ← Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ))] at hr
    apply hr.trans
    have h4 : (4:ℝ)^((q-1)*q⁻¹) ≤ 4 := by
      conv_rhs => rw [← Real.rpow_one (4:ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
      calc
        (q-1)*q⁻¹ ≤ q*q⁻¹ := by gcongr; linarith
        _ = 1 := mul_inv_cancel₀ (by linarith)
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hU _)
  have h :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hpq ((round_support n).mono hW₀)
      (ae_of_all _ hu₀) (Entropy.shell_memLp hW _) (Entropy.shell_memLp hu _)
  rw [one_div, one_div, ← heatRealPNorm_moment (by linarith : 0 < p) hW hW₀] at h
  rw [← hqinverse]
  exact h.trans (mul_le_mul_of_nonneg_left hb (heatRealPNorm_nonneg p W))

/-- The short-time gain before summing dyadic differences, with the sole
absolute constant multiplying the actual transported density. -/
theorem majorantLaw_heat_square :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
      SmoothPair ρ A → ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w → (∀ y, 0 ≤ w y) →
      (∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y) →
      (∫ y, w y ∂weighted ρ) ≤ 25/9 → ∀ p ≥ 3, ∀ t > 0, t ≤ 1 →
      ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → (∀ y, ‖y‖ = Real.sqrt n → |f y| ≤ 2) →
      (∫ x, heatApply (kernel n) t f x ^ 2 ∂majorantLaw ρ w) ≤
        D * p^(7/8 : ℝ) / Real.sqrt t * (∫ x, f x ^ 2 ∂round n)^(1-1/p : ℝ) := by
  obtain ⟨C,hC,h⟩ := heatMajorant_p_norm
  refine ⟨4*Real.exp (3/2)*C, by positivity,?_⟩
  intro n hn ρ A hPair w hw hw₀ hGen hMass p hp t ht ht₁ f hf hf₂
  have hn₀ : 0 < n := by omega
  let : IsProbabilityMeasure (weighted ρ) := hPair.2.2.1.1
  let ν := majorantLaw ρ w
  letI : IsFiniteMeasure ν := majorantLaw_finite hPair hw.continuous
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n := majorantLaw_support hPair
  let W := weightedHeatDensity (kernel n) (weighted ρ) w 1
  have hW : Continuous W :=
    (weightedHeatDensity_smooth hn₀ hPair.2.2.1.2.1 zero_lt_one hw).continuous
  have hW₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W x :=
    weightedHeatDensity_nonneg_on_sphere hn₀ hPair.2.2.1.2.1 hw₀ zero_lt_one hx
  let e := Real.exp (3/2) / Real.sqrt t
  have he : 0 ≤ e := by positivity
  have hcompar (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      firstVariationDensity ν t x ≤ e*W x := by
    rw [majorantLaw_density hw.continuous hw₀]
    exact weighted_actual_heat_density_le hn₀ hPair hw hw₀ hGen hx ht ht₁
  let u := fun x => f x ^ 2
  have hu : Continuous u := hf.continuous.pow 2
  have hUint : 0 ≤ ∫ x, u x ∂round n := integral_nonneg fun x => sq_nonneg (f x)
  have hLeft := finiteLaw_heat_square_le_density hn₀ hν ht hf
  have hD := (firstVariationDensity_smooth hn₀ hν ht).continuous
  have hI := (Smoothing.round_param n).integrable (hW.mul hu)
  calc
    _ ≤ ∫ x, firstVariationDensity ν t x * u x ∂round n := hLeft
    _ ≤ ∫ x, e*(W x*u x) ∂round n := by
      apply integral_mono_ae ((Smoothing.round_param n).integrable (hD.mul hu)) (hI.const_mul e)
      exact (round_support n).mono fun x hx => by
        change firstVariationDensity ν t x * u x ≤ e * (W x * u x)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcompar x hx) (sq_nonneg (f x))
    _ = e*(∫ x, W x*u x ∂round n) := integral_const_mul _ _
    _ ≤ e*(heatRealPNorm n p W * (4*(∫ x, u x ∂round n)^(1-1/p : ℝ))) :=
      mul_le_mul_of_nonneg_left (heat_majorant_holder hf.continuous hW hf₂ hW₀ hp) he
    _ ≤ e*((C*p^(7/8 : ℝ)) * (4*(∫ x, u x ∂round n)^(1-1/p : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h n hn ρ A hPair w hw hw₀ hGen hMass p
        (by linarith)) (by positivity)) he
    _ = _ := by unfold e; ring

end YauGap.Selection
