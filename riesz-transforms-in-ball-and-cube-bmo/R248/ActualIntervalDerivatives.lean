module

public import Mathlib
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import R248.ActualFullNorm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import R245.ActualP2Complete

/-! ## R248.HeatCube -/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace R248.HeatCube

/-! ### Section 3: Interval heat boundary and posterior variance bound -/

/-- Posterior variance upper bound from Section 3:
`Var(Y | X = x) = 2 t (1 - ((1 - m) ν(1) + (1 + m) ν(-1))) ≤ 2 t`
when `-1 < m < 1` and `ν(±1) ≥ 0`. -/
theorem posterior_variance_le {t m ν_pos ν_neg : ℝ}
    (ht : 0 < t) (hm1 : -1 < m) (hm2 : m < 1)
    (hνp : 0 ≤ ν_pos) (hνn : 0 ≤ ν_neg) :
    2 * t * (1 - ((1 - m) * ν_pos + (1 + m) * ν_neg)) ≤ 2 * t := by
  have hbdry : 0 ≤ (1 - m) * ν_pos + (1 + m) * ν_neg := by
    have h1 : 0 < 1 - m := sub_pos.mpr hm2
    have h2 : 0 < 1 + m := by linarith
    positivity
  nlinarith

/-- Nonnegativity of `κ_t = 1/(2t) - Var(Y | X = x)/(4t²)` whenever `Var(Y | X = x) ≤ 2t`. -/
theorem kappa_nonneg_of_var_le {t varY : ℝ} (ht : 0 < t) (hvar : varY ≤ 2 * t) :
    0 ≤ 1 / (2 * t) - varY / (4 * t ^ 2) := by
  have h : 1 / (2 * t) - varY / (4 * t ^ 2) = (2 * t - varY) / (4 * t ^ 2) := by
    field_simp [ne_of_gt ht] <;> ring
  rw [h]
  exact div_nonneg (sub_nonneg.mpr hvar) (by positivity)

/-- Combined posterior variance bound: `κ_t(x) ≥ 0` directly from `-1 < m < 1` and `ν(±1) ≥ 0`. -/
theorem kappa_nonneg {t m ν_pos ν_neg : ℝ}
    (ht : 0 < t) (hm1 : -1 < m) (hm2 : m < 1)
    (hνp : 0 ≤ ν_pos) (hνn : 0 ≤ ν_neg) :
    0 ≤ 1 / (2 * t) - (2 * t * (1 - ((1 - m) * ν_pos + (1 + m) * ν_neg))) / (4 * t ^ 2) :=
  kappa_nonneg_of_var_le ht (posterior_variance_le ht hm1 hm2 hνp hνn)

/-! ### Section 4: Commutator / weighted divergence algebraic identity (Eq. 4.1) -/

/-- Weighted adjoint operator `L_i h = -∂_i h - (∂_i log w_t) * h` for a separable
weight `log w_t(x) = ∑ j, φ_j(x_j)`. Here `d_i` represents `∂_i` and `φ'` represents `∂_i φ_i`. -/
def adjointOp {d : ℕ} (partDeriv : Fin d → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (φ' : Fin d → ℝ → ℝ) (i : Fin d) (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -partDeriv i h x - φ' i (x i) * h x

/-- Algebraic commutator identity (Eq. 4.1):
for commuting partial derivatives `∂_j ∂_i h = ∂_i ∂_j h` and a separable weight
`∂_j (φ'_i(x_i)) = δ_{ij} φ''_j(x_j)` with `κ_j = -φ''_j`,
we have `∂_j (L_i h) = L_i (∂_j h) + δ_{ij} κ_j(x_j) h`. -/
theorem commutator_identity {d : ℕ}
    (partDeriv : Fin d → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (φ' φ'' : Fin d → ℝ → ℝ)
    (h : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ)
    (i j : Fin d)
    (hneg : partDeriv j (fun y => -partDeriv i h y) x = -partDeriv j (partDeriv i h) x)
    (hsub : partDeriv j (fun y => -partDeriv i h y - φ' i (y i) * h y) x =
      partDeriv j (fun y => -partDeriv i h y) x - partDeriv j (fun y => φ' i (y i) * h y) x)
    (hmul : partDeriv j (fun y => φ' i (y i) * h y) x =
      partDeriv j (fun y => φ' i (y i)) x * h x + φ' i (x i) * partDeriv j h x)
    (hcomm : partDeriv j (partDeriv i h) x = partDeriv i (partDeriv j h) x)
    (hsep : partDeriv j (fun y => φ' i (y i)) x = if i = j then φ'' j (x j) else 0) :
    partDeriv j (adjointOp partDeriv φ' i h) x =
      adjointOp partDeriv φ' i (partDeriv j h) x +
        if i = j then (-φ'' j (x j)) * h x else 0 := by
  unfold adjointOp
  rw [hsub, hneg, hmul, hcomm, hsep]
  split_ifs <;> ring

/-- 1D instantiation of the commutator identity using Mathlib's `deriv`:
for `L h = -h' - φ' * h`, `(L h)' = L (h') + (-φ'') * h`. -/
theorem commutator_identity_1d {φ' h : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ' x)
    (hh : DifferentiableAt ℝ h x)
    (hh' : DifferentiableAt ℝ (deriv h) x) :
    deriv (fun y => -deriv h y - φ' y * h y) x =
      (-deriv (deriv h) x - φ' x * deriv h x) + (-deriv φ' x) * h x := by
  have h1 : HasDerivAt (fun y => -deriv h y) (-deriv (deriv h) x) x :=
    hh'.hasDerivAt.neg
  have h2 : HasDerivAt (fun y => φ' y * h y) (deriv φ' x * h x + φ' x * deriv h x) x :=
    hφ.hasDerivAt.mul hh.hasDerivAt
  have h3 := h1.fun_sub h2
  rw [h3.deriv]
  ring

/-! ### Section 4: Small-time Gaussian tail integral, mid-time log cost, large-time tail -/

/-- Change of variables `u = c / (d² t)` in the small-time Gaussian tail integral:
`√d * ∫ t in Ioo 0 (d^(-3)), exp(-c / (d² t)) / t = √d * ∫ u in Ioi (c * d), exp(-u) / u`. -/
theorem small_time_gaussian_cov {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt d * ∫ t in Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))),
        Real.exp (-c / (d ^ 2 * t)) / t =
      Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u := by
  congr 1
  have hcd : 0 < c * d := mul_pos hc hd
  -- Use `u = c / (d² t)` via `integral_image_eq_integral_abs_deriv_smul`
  let α : ℝ := c / d ^ 2
  have hα : 0 < α := by positivity
  have hbd : α * (d ^ (-(3 : ℝ)))⁻¹ = c * d := by
    change (c / d ^ 2) * (d ^ (-(3 : ℝ)))⁻¹ = c * d
    rw [← Real.rpow_neg (le_of_lt hd), neg_neg]
    have hd3 : d ^ (3 : ℝ) = d ^ 3 := by exact_mod_cast Real.rpow_natCast d 3
    rw [hd3]
    field_simp [ne_of_gt hd] <;> ring
  -- Map `t ↦ (c / d²) / t` from `Ioo 0 (d^(-3))` to `Ioi (c * d)` using `integral_image_eq_integral_abs_deriv_smul`
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))),
      HasDerivWithinAt (fun x : ℝ => α / x) (-α / t ^ 2) (Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ)))) t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht.1
    have h := (hasDerivAt_inv htne).const_mul α
    have heq : (fun x : ℝ => α * x⁻¹) = fun x : ℝ => α / x := by ext x; ring
    rw [heq] at h
    convert! h.hasDerivWithinAt using 1
    field_simp [htne]
  have hinj : Set.InjOn (fun x : ℝ => α / x) (Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ)))) := by
    intro x hx y hy hxy
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hyne : y ≠ 0 := ne_of_gt hy.1
    have hαne : α ≠ 0 := ne_of_gt hα
    have hmul : α * y = α * x := by
      have h1 : α / x * (x * y) = α / y * (x * y) := congrArg (· * (x * y)) hxy
      have hl : α / x * (x * y) = α * y := by field_simp [hxne] <;> ring
      have hr : α / y * (x * y) = α * x := by field_simp [hyne] <;> ring
      linarith
    exact (mul_left_cancel₀ hαne hmul).symm
  have himg : (fun x : ℝ => α / x) '' Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))) = Set.Ioi (c * d) := by
    ext u
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [Set.mem_Ioi]
      have h1 : α / d ^ (-(3 : ℝ)) < α / t :=
        div_lt_div_of_pos_left hα ht0 ht1
      calc c * d = α * (d ^ (-(3 : ℝ)))⁻¹ := hbd.symm
        _ = α / d ^ (-(3 : ℝ)) := by ring
        _ < α / t := h1
    · intro hu
      simp only [Set.mem_Ioi] at hu
      have hu0 : 0 < u := lt_trans hcd hu
      refine ⟨α / u, ⟨div_pos hα hu0, ?_⟩, ?_⟩
      · have h1 : α / u < α / (c * d) := div_lt_div_of_pos_left hα hcd hu
        have h2 : α / (c * d) = d ^ (-(3 : ℝ)) := by
          have : d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ := by
            rw [Real.rpow_neg (le_of_lt hd)]
            congr 1
            exact_mod_cast Real.rpow_natCast d 3
          rw [this]
          change (c / d ^ 2) / (c * d) = (d ^ 3)⁻¹
          field_simp [ne_of_gt hc, ne_of_gt hd] <;> ring
        linarith
      · field_simp [ne_of_gt hα, ne_of_gt hu0]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun u : ℝ => Real.exp (-u) / u)
  rw [himg] at hcov
  rw [hcov]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 : 0 < t := ht.1
  have htne : t ≠ 0 := ne_of_gt ht0
  simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hα, abs_of_pos (sq_pos_of_pos ht0)]
  rw [show -(α / t) = -c / (d ^ 2 * t) by change -(c / d ^ 2 / t) = _; ring]
  field_simp [htne, ne_of_gt hα] <;> ring

/-- Small-time Gaussian tail upper bound:
`√d * ∫ u in Ioi (c * d), exp(-u) / u ≤ (c * √d)⁻¹ * exp(-c * d)` for `c > 0`, `d > 0`. -/
theorem small_time_gaussian_bound {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u ≤
      (c * Real.sqrt d)⁻¹ * Real.exp (-(c * d)) := by
  have hcd : 0 < c * d := mul_pos hc hd
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (c * d)) := by
    have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (c * d)
    simpa using h
  have hbound : ∫ u in Set.Ioi (c * d), Real.exp (-u) / u ≤
      (c * d)⁻¹ * ∫ u in Set.Ioi (c * d), Real.exp (-u) := by
    rw [← MeasureTheory.integral_const_mul]
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) / u)
        (volume.restrict (Set.Ioi (c * d))) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div
        continuousOn_id (fun u hu => ne_of_gt (lt_trans hcd hu))).aestronglyMeasurable measurableSet_Ioi
    have hle : ∀ u ∈ Set.Ioi (c * d), Real.exp (-u) / u ≤ (c * d)⁻¹ * Real.exp (-u) := by
      intro u hu
      have hu_gt : c * d < u := hu
      have hu0 : 0 < u := lt_trans hcd hu_gt
      have hinv_le : u⁻¹ ≤ (c * d)⁻¹ := by
        have h : u⁻¹ * u ≤ (c * d)⁻¹ * u := by
          rw [inv_mul_cancel₀ (ne_of_gt hu0)]
          calc (1 : ℝ) = (c * d)⁻¹ * (c * d) := (inv_mul_cancel₀ (ne_of_gt hcd)).symm
            _ ≤ (c * d)⁻¹ * u := mul_le_mul_of_nonneg_left (le_of_lt hu_gt) (by positivity)
        exact le_of_mul_le_mul_right h hu0
      calc Real.exp (-u) / u
          = u⁻¹ * Real.exp (-u) := by ring
        _ ≤ (c * d)⁻¹ * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)
    have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi (c * d)) := by
      refine (hint_exp.const_mul (c * d)⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans hcd hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (le_of_lt hu0))]
      exact hle u hu
    exact MeasureTheory.setIntegral_mono_on hint_lhs (hint_exp.const_mul (c * d)⁻¹)
      measurableSet_Ioi hle
  have heval : ∫ u in Set.Ioi (c * d), Real.exp (-u) = Real.exp (-(c * d)) := by
    have h := integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (c * d)
    simpa using h
  rw [heval] at hbound
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  calc Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u
      ≤ Real.sqrt d * ((c * d)⁻¹ * Real.exp (-(c * d))) := by gcongr
    _ = (c * Real.sqrt d)⁻¹ * Real.exp (-(c * d)) := by
        have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd)
        field_simp [ne_of_gt hc, ne_of_gt hsd]
        exact Real.sq_sqrt hd.le

/-- Mid-time Cauchy–Schwarz cost: `∫_{d^(-3)}^1 t⁻¹ dt = 3 * log d` for `d ≥ 1`. -/
theorem mid_time_log_integral {d : ℝ} (hd : 1 ≤ d) :
    ∫ t in d ^ (-(3 : ℝ))..1, t⁻¹ = 3 * Real.log d := by
  have hd_pos : 0 < d := by linarith
  have hlow_pos : 0 < d ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  have hlow_le : d ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)
  have h0_not : (0 : ℝ) ∉ Set.uIcc (d ^ (-(3 : ℝ))) 1 := by
    rw [Set.uIcc_of_le hlow_le]
    intro h
    linarith [h.1]
  rw [integral_inv h0_not, one_div, Real.log_inv, Real.log_rpow hd_pos]
  ring

/-- Mid-time Cauchy–Schwarz square-root cost bound: `√(3 * log d) ≤ √(3 * log (d + 2))`. -/
theorem mid_time_sqrt_log_le {d : ℝ} (hd : 1 ≤ d) :
    Real.sqrt (3 * Real.log d) ≤ Real.sqrt (3 * Real.log (d + 2)) := by
  apply Real.sqrt_le_sqrt
  gcongr
  linarith

/-- Large-time integrable tail: `∫_1^∞ t^(-3/2) dt = 2`. -/
theorem large_time_tail_integral :
    ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) = 2 := by
  rw [integral_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
  norm_num

end R248.HeatCube

end

/-! ## R248.ActualIntervalPosterior -/

@[expose] public section

/-! True one-dimensional Gaussian posterior over the interval [-1,1]:
actual moments, derivatives of its normalizing density and mean, variance
and nonnegative curvature from the exact boundary integration formula. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000

def intervalI:Set ℝ:=Icc (-1) 1
def rawGaussian (t x y:ℝ):ℝ:=Real.exp (-(x-y)^2/(4*t))
def postMoment (t:ℝ) (k:ℕ) (x:ℝ):ℝ:=∫ y in intervalI,y^k*rawGaussian t x y
def postMean (t x:ℝ):ℝ:=postMoment t 1 x/postMoment t 0 x
def postVariance (t x:ℝ):ℝ:=postMoment t 2 x/postMoment t 0 x-(postMean t x)^2
def intervalDensity (t x:ℝ):ℝ:=(1/(2*Real.sqrt (4*Real.pi*t)))*postMoment t 0 x
def posteriorCurvature (t x:ℝ):ℝ:=1/(2*t)-postVariance t x/(4*t^2)

theorem rawGaussian_pos (t x y:ℝ):0< rawGaussian t x y:=Real.exp_pos _

theorem rawGaussian_le_one {t:ℝ} (ht:0< t) (x y:ℝ):rawGaussian t x y≤1:=by
  unfold rawGaussian
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem rawGaussian_hasDerivAt_x {t x y:ℝ} (ht:0< t):
    HasDerivAt (fun x=>rawGaussian t x y) ((y-x)/(2*t)*rawGaussian t x y) x:=by
  have H:=((((hasDerivAt_id x).sub_const y).pow 2).neg.div_const (4*t)).exp
  convert! H using 1 <;> try rfl
  simp only [rawGaussian,id_eq,Pi.pow_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring

theorem rawGaussian_hasDerivAt_y {t x y:ℝ} (ht:0< t):
    HasDerivAt (rawGaussian t x) ((x-y)/(2*t)*rawGaussian t x y) y:=by
  have H:=((((hasDerivAt_const y x).sub (hasDerivAt_id y)).pow 2).neg.div_const (4*t)).exp
  convert! H using 1 <;> try rfl
  simp only [rawGaussian,id_eq,Pi.pow_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring

theorem moment_integrable (t:ℝ) (k:ℕ) (x:ℝ):IntegrableOn (fun y=>y^k*rawGaussian t x y) intervalI:=by
  unfold rawGaussian intervalI
  exact (show Continuous (fun y:ℝ=>y^k*Real.exp (-(x-y)^2/(4*t))) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem postMoment_zero_pos (t x:ℝ):0< postMoment t 0 x:=by
  unfold postMoment
  simp only [pow_zero,one_mul]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hfi:=by simpa using moment_integrable t 0 x)]
  · have he:Function.support (rawGaussian t x)∩intervalI=intervalI:=by
      ext y;simp [Function.support,rawGaussian_pos t x y |>.ne']
    rw [he,intervalI,volume_Icc]
    norm_num
  · exact Eventually.of_forall fun y=>(rawGaussian_pos t x y).le

theorem intervalDensity_pos {t:ℝ} (ht:0< t) (x:ℝ):0 < intervalDensity t x:=by
  unfold intervalDensity
  have h:=postMoment_zero_pos t x
  positivity

theorem postMoment_hasDerivAt {t:ℝ} (ht:0< t) (k:ℕ) (x:ℝ):
    HasDerivAt (postMoment t k) ((postMoment t (k+1) x-x*postMoment t k x)/(2*t)) x:=by
  let F:ℝ→ℝ→ℝ:=fun x y=>y^k*rawGaussian t x y
  let F':ℝ→ℝ→ℝ:=fun x y=>y^k*((y-x)/(2*t)*rawGaussian t x y)
  let μ:Measure ℝ:=volume.restrict intervalI
  let C:ℝ:=(2+|x|)/(2*t)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ,intervalI];rw [Measure.restrict_apply_univ,volume_Icc];norm_num⟩
  have hm:∀ x,AEStronglyMeasurable (F x) μ:=fun x=> (moment_integrable t k x).aestronglyMeasurable
  have hF'M:Continuous (F' x):=by unfold F' rawGaussian;fun_prop
  have hbound:∀ᵐ y ∂μ,∀ z∈ball x 1,‖F' z y‖≤ C:=by
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    intro z hz
    have hy1:|y|≤1:=abs_le.mpr hy
    have hz1:|z-x|<1:=by simpa [mem_ball,Real.dist_eq] using hz
    have hz2:|z|≤|x|+1:=by
      have H:=abs_add_le (z-x) x
      rw [sub_add_cancel] at H
      linarith
    have hyz:|y-z|≤2+|x|:=by
      have H:=abs_sub y z
      linarith
    unfold F' C
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_mul,abs_div,
      abs_of_pos (show 0<2*t by positivity),abs_of_pos (rawGaussian_pos t z y)]
    have hpow:|y|^k≤1:=by simpa using pow_le_pow_left₀ (abs_nonneg y) hy1 k
    calc
      _≤1*((2+|x|)/(2*t)*1):=by
        apply mul_le_mul hpow _ (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (rawGaussian_pos t z y).le) (by norm_num)
        apply mul_le_mul (div_le_div_of_nonneg_right hyz (by positivity)) (rawGaussian_le_one ht z y) (rawGaussian_pos t z y).le (by positivity)
      _=_:=by ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (μ:=μ)
    (x₀:=x) (bound:=fun _=>C) (s:=ball x 1) (ball_mem_nhds x one_pos)
    (Eventually.of_forall hm) (moment_integrable t k x) hF'M.aestronglyMeasurable hbound (integrable_const C)
    (Eventually.of_forall fun y z hz=>(rawGaussian_hasDerivAt_x (x:=z) (y:=y) ht).const_mul (y^k))
  convert! H.2 using 1
  have hi1:=moment_integrable t (k+1) x
  have hi2:IntegrableOn (fun y=>x*(y^k*rawGaussian t x y)) intervalI:=(moment_integrable t k x).const_mul x
  unfold postMoment
  rw [←integral_const_mul x,←integral_sub hi1 hi2,←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp [F'];rw [pow_succ];ring

theorem postMean_bounds (t x:ℝ):-1≤ postMean t x ∧ postMean t x≤1:=by
  have hp:=postMoment_zero_pos t x
  unfold postMean
  constructor
  · apply (le_div_iff₀ hp).mpr
    unfold postMoment
    rw [←integral_const_mul]
    apply integral_mono_ae ((moment_integrable t 0 x).const_mul (-1)) (moment_integrable t 1 x)
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    simp only [pow_zero,one_mul,pow_one]
    exact mul_le_mul_of_nonneg_right hy.1 (rawGaussian_pos t x y).le
  · apply (div_le_iff₀ hp).mpr
    unfold postMoment
    rw [one_mul]
    apply integral_mono_ae (moment_integrable t 1 x) (moment_integrable t 0 x)
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    simp only [pow_zero,pow_one]
    exact mul_le_mul_of_nonneg_right hy.2 (rawGaussian_pos t x y).le

theorem postVariance_boundary_identity {t:ℝ} (ht:0< t) (x:ℝ):
    postVariance t x=2*t*(1-((1-postMean t x)*rawGaussian t x 1+
      (1+postMean t x)*rawGaussian t x (-1))/postMoment t 0 x):=by
  let m:=postMean t x
  let B:ℝ→ℝ:=fun y=>(y-m)*rawGaussian t x y
  let B':ℝ→ℝ:=fun y=>rawGaussian t x y+(y-m)*((x-y)/(2*t)*rawGaussian t x y)
  have hdiff:∀ y,HasDerivAt B (B' y) y:=by
    intro y
    convert! ((hasDerivAt_id y).sub_const m).mul (rawGaussian_hasDerivAt_y (x:=x) (y:=y) ht) using 1
    dsimp [B'];ring
  have hcont:Continuous B':=by unfold B' rawGaussian;fun_prop
  have H:∫ y in (-1:ℝ)..1,B' y = B 1-B (-1):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy=>hdiff y) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_Icc_eq_integral_Ioc] at H
  have H1:∫ y in intervalI,B' y =
      postMoment t 0 x+((x+m)*postMoment t 1 x-postMoment t 2 x-x*m*postMoment t 0 x)/(2*t):=by
    unfold postMoment
    simp only [pow_zero,one_mul,pow_one]
    have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
    have h1:IntegrableOn (fun y=>y*rawGaussian t x y) intervalI:=by simpa using moment_integrable t 1 x
    have h2:=moment_integrable t 2 x
    have hA:IntegrableOn (fun y:ℝ=>(x+m)*(y*rawGaussian t x y)-y^2*rawGaussian t x y) intervalI:=
      (h1.const_mul (x+m)).sub h2
    have hB:IntegrableOn (fun y:ℝ=>(x+m)*(y*rawGaussian t x y)-y^2*rawGaussian t x y-x*m*rawGaussian t x y) intervalI:=
      hA.sub (h0.const_mul (x*m))
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (h1.const_mul (x+m)) h2,
      ←integral_sub hA (h0.const_mul (x*m)),←integral_div,
      ←integral_add h0 (hB.div_const (2*t))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by dsimp [B'];ring
  change (∫ y in intervalI,B' y)=_ at H
  rw [H1] at H
  dsimp [B] at H
  have hp:=postMoment_zero_pos t x
  have hm:m=postMoment t 1 x/postMoment t 0 x:=rfl
  unfold postVariance
  change postMoment t 2 x/postMoment t 0 x-m^2=_
  field_simp [hp.ne',ht.ne'] at H ⊢
  field_simp [hp.ne'] at hm
  linear_combination -H - (x+m)*hm

theorem postVariance_le {t:ℝ} (ht:0< t) (x:ℝ):postVariance t x≤2*t:=by
  rw [postVariance_boundary_identity ht x]
  have hm:=postMean_bounds t x
  have h1:0≤(1-postMean t x)*rawGaussian t x 1:=mul_nonneg (by linarith [hm.2]) (rawGaussian_pos t x 1).le
  have h2:0≤(1+postMean t x)*rawGaussian t x (-1):=mul_nonneg (by linarith [hm.1]) (rawGaussian_pos t x (-1)).le
  have h3:0≤((1-postMean t x)*rawGaussian t x 1+(1+postMean t x)*rawGaussian t x (-1))/postMoment t 0 x:=
    div_nonneg (add_nonneg h1 h2) (postMoment_zero_pos t x).le
  nlinarith

theorem posteriorCurvature_nonneg {t:ℝ} (ht:0< t) (x:ℝ):0≤ posteriorCurvature t x:=
  R248.HeatCube.kappa_nonneg_of_var_le ht (postVariance_le ht x)

theorem postMean_hasDerivAt {t:ℝ} (ht:0< t) (x:ℝ):
    HasDerivAt (postMean t) (postVariance t x/(2*t)) x:=by
  have hp:=postMoment_zero_pos t x
  have H:HasDerivAt (postMean t)
      (((postMoment t 2 x-x*postMoment t 1 x)/(2*t)*postMoment t 0 x-
        postMoment t 1 x*((postMoment t 1 x-x*postMoment t 0 x)/(2*t)))/(postMoment t 0 x)^2) x:=
    (postMoment_hasDerivAt ht 1 x).div (postMoment_hasDerivAt ht 0 x) hp.ne'
  convert! H using 1
  unfold postVariance postMean
  field_simp [hp.ne',ht.ne'] <;> ring

theorem interval_logDensity_hasDerivAt {t:ℝ} (ht:0< t) (x:ℝ):
    HasDerivAt (fun x=>Real.log (intervalDensity t x)) ((postMean t x-x)/(2*t)) x:=by
  have hp:=postMoment_zero_pos t x
  have hD:= (postMoment_hasDerivAt ht 0 x).const_mul (1/(2*Real.sqrt (4*Real.pi*t)))
  have hLog:=hD.log (intervalDensity_pos ht x).ne'
  convert! hLog using 1
  unfold postMean
  field_simp [hp.ne',ht.ne',ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0<4*Real.pi*t))] <;> ring

theorem posteriorCurvature_eq_neg_logDensity_deriv2 {t:ℝ} (ht:0< t) (x:ℝ):
    posteriorCurvature t x= -deriv (deriv (fun x=>Real.log (intervalDensity t x))) x:=by
  have H:(deriv (fun x=>Real.log (intervalDensity t x)))=fun x=>(postMean t x-x)/(2*t):=
    funext fun x=>(interval_logDensity_hasDerivAt ht x).deriv
  rw [H]
  have HH:=((postMean_hasDerivAt ht x).fun_sub (hasDerivAt_id x)).div_const (2*t)
  try simp only [id_eq] at HH
  rw [HH.deriv]
  unfold posteriorCurvature
  field_simp [ht.ne'] <;> ring

end
end R248.Actual

end

/-! ## R248.ActualHardyColumn -/

@[expose] public section

/-! A direct positive-column calculation replacing the two scale changes
in the manuscript's interval Hardy argument. The actual two-variable
kernel is integrated in time by Gamma(2), then in the exterior distance.
Its column mass is bounded independently of the source distance. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

def hardyShape (u:ℝ):ℝ:=Real.sqrt u/(1+u)^2

theorem hardyShape_nonneg (u:ℝ):0≤ hardyShape u:=by unfold hardyShape;positivity

theorem hardyShape_integrable:IntegrableOn hardyShape (Ioi 0):=by
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    have H:ContinuousOn hardyShape (Icc (0:ℝ) 1):=by
      unfold hardyShape
      exact continuous_sqrt.continuousOn.div (by fun_prop) (fun u hu=>by have := hu.1;positivity)
    exact H.integrableOn_compact isCompact_Icc
  · apply (integrableOn_Ioi_rpow_of_lt (a:=-3/2) (by norm_num) (by norm_num : (0:ℝ)<1)).mono'
      ((continuous_sqrt.measurable.div (by fun_prop)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0:0< u:=lt_trans zero_lt_one hu
    change ‖hardyShape u‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (hardyShape_nonneg _)]
    unfold hardyShape
    calc
      _≤ Real.sqrt u/u^2:=div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hu0) (by nlinarith)
      _=u^(-3/2:ℝ):=by
        rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hu0]
        congr 1
        ring

theorem hardyShape_integral_le:∫ u in Ioi 0,hardyShape u≤3:=by
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),setIntegral_union
    (show Disjoint (Ioc (0:ℝ) 1) (Ioi 1) from Set.disjoint_left.mpr fun u hu hv=>not_lt_of_ge hu.2 hv) measurableSet_Ioi
    (hardyShape_integrable.mono_set Ioc_subset_Ioi_self)
    (hardyShape_integrable.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hlow:∫ u in Ioc (0:ℝ) 1,hardyShape u≤1:=by
    calc
      _≤∫ _ in Ioc (0:ℝ) 1,(1:ℝ):=by
        apply setIntegral_mono_on (hardyShape_integrable.mono_set Ioc_subset_Ioi_self) (by
          exact integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne) measurableSet_Ioc
        intro u hu
        unfold hardyShape
        apply (div_le_iff₀ (sq_pos_of_pos (by linarith [hu.1]))).mpr
        have H:Real.sqrt u≤1:=by simpa using Real.sqrt_le_sqrt hu.2
        nlinarith [hu.1]
      _=_:=by rw [integral_const];simp [measureReal_def,volume_Ioc]
  have hhi:∫ u in Ioi (1:ℝ),hardyShape u≤2:=by
    calc
      _≤∫ u in Ioi (1:ℝ),u^(-3/2:ℝ):=by
        apply setIntegral_mono_on (hardyShape_integrable.mono_set (Ioi_subset_Ioi zero_le_one))
          (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) measurableSet_Ioi
        intro u hu
        have hu0:0< u:=lt_trans zero_lt_one hu
        unfold hardyShape
        calc
          _≤ Real.sqrt u/u^2:=div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hu0) (by nlinarith)
          _=u^(-3/2:ℝ):=by rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hu0];congr 1;ring
      _=_:=by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num
  linarith

def hardyA (z a:ℝ):ℝ:=Real.sqrt a*Real.sqrt z/(a+z)^2

theorem hardyA_scaled {z a:ℝ} (hz:0< z) (ha:0< a):
    hardyA z a=z⁻¹*hardyShape (z⁻¹*a):=by
  unfold hardyA hardyShape
  rw [Real.sqrt_mul (inv_nonneg.mpr hz.le),Real.sqrt_inv]
  have hs:0< Real.sqrt z:=Real.sqrt_pos.mpr hz
  have hsz:Real.sqrt z^2=z:=Real.sq_sqrt hz.le
  field_simp [hz.ne',hs.ne',show a+z≠0 by positivity]
  rw [hsz]; ring

theorem hardyA_integrable {z:ℝ} (hz:0< z):IntegrableOn (hardyA z) (Ioi 0):=by
  have H:IntegrableOn (fun a=>hardyShape (z⁻¹*a)) (Ioi 0):=
    (integrableOn_Ioi_comp_mul_left_iff hardyShape 0 (inv_pos.mpr hz)).mpr (by simpa using hardyShape_integrable)
  exact (integrableOn_congr_fun (fun a ha=>(hardyA_scaled hz ha).symm) measurableSet_Ioi).mp (H.const_mul _)

theorem hardyA_integral_le {z:ℝ} (hz:0< z):∫ a in Ioi 0,hardyA z a≤3:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha=>hardyA_scaled hz ha),integral_const_mul,
    integral_comp_mul_left_Ioi hardyShape 0 (inv_pos.mpr hz)]
  simp only [mul_zero,inv_inv,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]
  exact hardyShape_integral_le

def hardyColumn (z a t:ℝ):ℝ:=a^2*Real.sqrt a*Real.sqrt z *
  inverseGammaClock 2 (a*(a+z)/4) t

theorem hardyColumn_measurable (z:ℝ):Measurable (fun p:ℝ×ℝ=>hardyColumn z p.1 p.2):=by
  unfold hardyColumn inverseGammaClock
  fun_prop

theorem hardyColumn_nonneg {z a t:ℝ} (ha:0≤ a) (ht:0≤ t):0≤ hardyColumn z a t:=by
  unfold hardyColumn inverseGammaClock;positivity

theorem hardyColumn_time_integrable {z a:ℝ} (hz:0< z) (ha:0< a):
    IntegrableOn (hardyColumn z a) (Ioi 0):=
  (inverseGamma_integrable (a:=2) (by norm_num) (by positivity)).const_mul _

theorem hardyColumn_time_integral {z a:ℝ} (hz:0< z) (ha:0< a):
    ∫ t in Ioi 0,hardyColumn z a t=16*hardyA z a:=by
  unfold hardyColumn hardyA
  rw [integral_const_mul,inverseGamma_integral (a:=2) (by norm_num) (by positivity),show Real.Gamma 2=1 by rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one,mul_one]]
  norm_num
  field_simp [ha.ne',show a+z≠0 by positivity] <;> ring

theorem hardyColumn_prod_integrable {z:ℝ} (hz:0< z):
    Integrable (fun p:ℝ×ℝ=>hardyColumn z p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))):=by
  apply (integrable_prod_iff (hardyColumn_measurable z).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact hardyColumn_time_integrable hz ha
  · apply ((hardyA_integrable hz).const_mul 16).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [←hardyColumn_time_integral hz ha]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (abs_of_nonneg (hardyColumn_nonneg (le_of_lt ha) (le_of_lt ht))).symm

theorem hardyColumn_integral_le {z:ℝ} (hz:0< z):
    ∫ a in Ioi 0,∫ t in Ioi 0,hardyColumn z a t≤48:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha=>hardyColumn_time_integral hz ha),integral_const_mul]
  linarith [hardyA_integral_le hz]

end
end R248.Actual

end

/-! ## R248.ActualIntervalBoundary -/

@[expose] public section

/-! Actual normalized one-dimensional interval heat data and exterior
pointwise estimates of the manuscript. The derivative estimate is for
any measurable bounded complex q on the actual interval. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 350000

def intervalPref (t:ℝ):ℝ:=1/Real.sqrt (4*Real.pi*t)
def intervalW (t x:ℝ):ℝ:=intervalPref t*postMoment t 0 x
def intervalHeat (t:ℝ) (q:ℝ→ℂ) (x:ℝ):ℂ:=
  (intervalPref t:ℂ)*∫ y in intervalI,(rawGaussian t x y:ℂ)*q y
def intervalHeatGrad (t:ℝ) (q:ℝ→ℂ) (x:ℝ):ℂ:=
  (intervalPref t:ℂ)*∫ y in intervalI,(((y-x)/(2*t)*rawGaussian t x y:ℝ):ℂ)*q y

theorem intervalPref_pos {t:ℝ} (ht:0< t):0 < intervalPref t:=by unfold intervalPref;positivity
theorem intervalW_pos {t:ℝ} (ht:0< t) (x:ℝ):0 < intervalW t x:=
  mul_pos (intervalPref_pos ht) (postMoment_zero_pos t x)
theorem intervalW_eq_density (t x:ℝ):intervalW t x=2*intervalDensity t x:=by
  unfold intervalW intervalDensity intervalPref
  ring

theorem intervalPref_sqrt {t:ℝ} (ht:0< t):
    intervalPref t=1/(2*Real.sqrt Real.pi*Real.sqrt t):=by
  unfold intervalPref
  rw [Real.sqrt_mul (by positivity : 0≤4*Real.pi),Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
    show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

theorem interval_flip_integral (h:ℝ→ℂ):
    ∫ y in intervalI,h y=∫ z in Icc (0:ℝ) 2,h (1-z):=by
  have H:=integral_sub_left_eq_self (intervalI.indicator h) volume (1:ℝ)
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)] at H
  rw [←integral_indicator (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 2))]
  rw [←H]
  apply integral_congr_ae
  filter_upwards with z
  have he:1-z∈intervalI↔z∈Icc (0:ℝ) 2:=by
    change (-1:ℝ)≤1-z ∧ 1-z≤1 ↔ 0≤ z∧z≤2
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:z∈Icc (0:ℝ) 2
  · simp [h,he.mpr h]
  · simp [h,show 1-z∉intervalI from fun hz=>h (he.mp hz)]

theorem interval_flip_integral_real (h:ℝ→ℝ):
    ∫ y in intervalI,h y=∫ z in Icc (0:ℝ) 2,h (1-z):=by
  have H:=interval_flip_integral (fun y=>(h y:ℂ))
  rw [integral_complex_ofReal,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

theorem exteriorWeight_formula (t a:ℝ):
    intervalW t (1+a)=intervalPref t*∫ z in Icc (0:ℝ) 2,Real.exp (-(a+z)^2/(4*t)):=by
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  rw [interval_flip_integral_real]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change Real.exp (-(1+a-(1-z))^2/(4*t))=_
  rw [show 1+a-(1-z)=a+z by ring]

def boundaryWeightConstant:ℝ:=Real.exp (-3/4)/(2*Real.sqrt Real.pi)

theorem boundaryWeightConstant_pos:0< boundaryWeightConstant:=by unfold boundaryWeightConstant;positivity

theorem exteriorWeight_lower {t a:ℝ} (ht:0< t) (ht1:t≤1) (ha:Real.sqrt t≤ a):
    boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t))≤ intervalW t (1+a):=by
  have ha0:0< a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hta:0< t/a:=by positivity
  have htsq:Real.sqrt t^2=t:=Real.sq_sqrt ht.le
  have htt:t/a≤ Real.sqrt t:=by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg t)]
  have htl:t/a≤1:=htt.trans (by simpa using Real.sqrt_le_sqrt ht1)
  let C:=Real.exp (-a^2/(4*t)-3/4)
  have hInt:IntegrableOn (fun z:ℝ=>Real.exp (-(a+z)^2/(4*t))) (Icc 0 2):=
    (show Continuous (fun z:ℝ=>Real.exp (-(a+z)^2/(4*t))) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hge:∀ z∈Icc (0:ℝ) (t/a), C≤ Real.exp (-(a+z)^2/(4*t)):=by
    intro z hz
    have hz0:0≤ z:=hz.1
    have haz:a*z≤ t:=by
      have H: z*a≤ t:=(le_div_iff₀ ha0).mp hz.2
      linarith
    have hzsq:z^2≤ t:=by
      calc
        _≤ Real.sqrt t^2:=pow_le_pow_left₀ hz0 (hz.2.trans htt) _
        _=t:=htsq
    unfold C
    apply Real.exp_le_exp.mpr
    rw [show -a^2/(4*t)-3/4=(-a^2-3*t)/(4*t) by field_simp [ht.ne'] <;> ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hsub:Icc (0:ℝ) (t/a)⊆Icc 0 2:=fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  have hlow:∫ z in Icc (0:ℝ) 2,Real.exp (-(a+z)^2/(4*t))≥(t/a)*C:=by
    calc
      (t/a)*C=(∫ _ in Icc (0:ℝ) (t/a),C):=by
        rw [integral_const,Measure.real,Measure.restrict_apply_univ,volume_Icc,sub_zero,
          ENNReal.toReal_ofReal hta.le,smul_eq_mul]
      _≤∫ z in Icc (0:ℝ) (t/a),Real.exp (-(a+z)^2/(4*t)):=by
        apply setIntegral_mono_on _ (hInt.mono_set hsub) measurableSet_Icc hge
        exact integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact eNorm_ne_top)
      _≤_:=setIntegral_mono_set hInt (Eventually.of_forall fun _=>(Real.exp_pos _).le) (Eventually.of_forall hsub)
  rw [exteriorWeight_formula]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (intervalPref_pos ht).le)
  unfold boundaryWeightConstant C
  rw [intervalPref_sqrt ht,Real.exp_sub]
  have hs:0< Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hp:0< Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
  apply le_of_eq
  rw [show (-3/4:ℝ)=-(3/4) by ring,Real.exp_neg]
  field_simp [ha0.ne',hs.ne',hp.ne',Real.exp_ne_zero]
  rw [htsq]

def shiftedInput (q:ℝ→ℂ):ℝ→ℂ:=(Icc (0:ℝ) 2).indicator (fun z=>q (1-z))

theorem exteriorDerivative_formula (t a:ℝ) (q:ℝ→ℂ):
    intervalHeatGrad t q (1+a)=
      (intervalPref t:ℂ)*∫ z in Icc (0:ℝ) 2, ((-(a+z)/(2*t)*Real.exp (-(a+z)^2/(4*t)):ℝ):ℂ)*q (1-z):=by
  unfold intervalHeatGrad
  rw [interval_flip_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold rawGaussian
  rw [show 1-z-(1+a)= -(a+z) by ring,show 1+a-(1-z)=a+z by ring]

theorem exteriorDerivative_point_kernel {t a z:ℝ} (ht:0< t) (ha:Real.sqrt t≤ a) (hz:0≤ z):
    (a+z)*Real.exp (-(a+z)^2/(4*t))≤4*a*Real.exp (-a^2/(4*t))*Real.exp (-a*z/(4*t)):=by
  have ha0:0< a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have ha2:t≤ a^2:=by nlinarith [Real.sq_sqrt ht.le,pow_le_pow_left₀ (Real.sqrt_nonneg t) ha 2]
  have hu:0≤ a*z/t:=by positivity
  have h1:a+z≤ a*(1+a*z/t):=by
    have h:t*z≤ a^2*z:=mul_le_mul_of_nonneg_right ha2 hz
    rw [show a*(1+a*z/t)=(a*t+a^2*z)/t by field_simp [ht.ne'] <;> ring]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have h2:1+a*z/t≤4*Real.exp (a*z/(4*t)):=by
    have H:=Real.add_one_le_exp (a*z/(4*t))
    rw [show a*z/t=4*(a*z/(4*t)) by ring]
    linarith
  have he:-(a+z)^2/(4*t)≤ -a^2/(4*t)-a*z/(2*t):=by
    rw [show -a^2/(4*t)-a*z/(2*t)=(-a^2-2*a*z)/(4*t) by field_simp [ht.ne'] <;> ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg z]
  calc
    _≤(a*(1+a*z/t))*Real.exp (-a^2/(4*t)-a*z/(2*t)):=
      mul_le_mul h1 (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
    _≤(a*(4*Real.exp (a*z/(4*t))))*Real.exp (-a^2/(4*t)-a*z/(2*t)):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ha0.le) (Real.exp_nonneg _)
    _=_:=by
      calc
        _=4*a*(Real.exp (a*z/(4*t))*Real.exp (-a^2/(4*t)-a*z/(2*t))):=by ring
        _=4*a*Real.exp (-a^2/(4*t)-a*z/(4*t)):=by rw [←Real.exp_add];congr 2;ring
        _=_:=by rw [show -a^2/(4*t)-a*z/(4*t)= -a^2/(4*t)+(-a*z/(4*t)) by ring,Real.exp_add];ring

theorem exteriorDerivative_upper {t a:ℝ} (ht:0< t) (ha:Real.sqrt t≤ a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ‖intervalHeatGrad t q (1+a)‖≤
      (2*intervalPref t*a/t)*Real.exp (-a^2/(4*t))*
        ∫ z in Icc (0:ℝ) 2,Real.exp (-a*z/(4*t))*‖q (1-z)‖:=by
  have ha0:0< a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hI:IntegrableOn (fun z:ℝ=>Real.exp (-a*z/(4*t))*‖q (1-z)‖) (Icc 0 2):=by
    letI:IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 2):Measure ℝ):=⟨by rw [Measure.restrict_apply_univ,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    apply (integrable_const M).mono'
      ((Real.continuous_exp.measurable.comp (by fun_prop)).mul ((hq.comp (measurable_const.sub measurable_id)).norm)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have H:0≤ z:=hz.1
    change ‖Real.exp (-a*z/(4*t))*‖q (1-z)‖‖≤ M
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    have he:Real.exp (-a*z/(4*t))≤1:=Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) H) (by positivity))
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hbd _ )
  rw [exteriorDerivative_formula,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (intervalPref_pos ht)]
  have hInt:=hI.const_mul (2*a/t*Real.exp (-a^2/(4*t)))
  have H:‖∫ z in Icc (0:ℝ) 2, ((-(a+z)/(2*t)*Real.exp (-(a+z)^2/(4*t)):ℝ):ℂ)*q (1-z)‖≤
      ∫ z in Icc (0:ℝ) 2,(2*a/t*Real.exp (-a^2/(4*t)))*(Real.exp (-a*z/(4*t))*‖q (1-z)‖):=by
    apply norm_integral_le_of_norm_le hInt
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,
      abs_of_nonneg (by linarith [hz.1] :0≤ a+z),abs_of_pos (show 0<2*t by positivity),abs_of_pos (Real.exp_pos _)]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have H:=exteriorDerivative_point_kernel ht ha hz.1
    have H':(a+z)*Real.exp (-(a+z)^2/(4*t))/(2*t)≤4*a*Real.exp (-a^2/(4*t))*Real.exp (-a*z/(4*t))/(2*t):=
      div_le_div_of_nonneg_right H (by positivity)
    convert! H' using 1 <;> ring
  rw [integral_const_mul] at H
  calc
    _≤ intervalPref t*(2*a/t*Real.exp (-a^2/(4*t))*(∫ z in Icc (0:ℝ) 2,Real.exp (-a*z/(4*t))*‖q (1-z)‖)):=
      mul_le_mul_of_nonneg_left H (intervalPref_pos ht).le
    _=_:=by ring

end
end R248.Actual

end

/-! ## R248.ActualHardySchur -/

@[expose] public section

/-! Real positive Schur receiver and true L² weighted Cauchy inequality
for the exterior Gaussian interval estimate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem hardyColumn_lintegral_le {z:ℝ} (hz:0< z):
    ∫⁻ p:ℝ×ℝ,ENNReal.ofReal (hardyColumn z p.1 p.2) ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))≤48:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hpos:∀ᵐ p:ℝ×ℝ ∂(μ.prod μ),0≤ hardyColumn z p.1 p.2:=by
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi)),
      ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi))] with p h1 h2
    exact hardyColumn_nonneg (le_of_lt h1) (le_of_lt h2)
  rw [←ofReal_integral_eq_lintegral_ofReal (hardyColumn_prod_integrable hz) hpos,integral_prod _ (hardyColumn_prod_integrable hz)]
  exact (ENNReal.ofReal_le_ofReal (hardyColumn_integral_le hz)).trans (by norm_num)

theorem hardyColumn_joint_measurable:Measurable (fun z:ℝ×(ℝ×ℝ)=>hardyColumn z.1 z.2.1 z.2.2):=by
  unfold hardyColumn inverseGammaClock
  fun_prop

theorem hardyColumn_receiver {g:ℝ→ℝ} (hg:Measurable g):
    ∫⁻ p:ℝ×ℝ, (∫⁻ z in Ioi 0, ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (g z)^2)
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))
      ≤48*∫⁻ z in Ioi 0,ENNReal.ofReal (g z)^2:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let ν:=μ.prod μ
  let h:ℝ→ℝ×ℝ→ℝ≥0∞:=fun z p=>ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (g z)^2
  have hm:Measurable (Function.uncurry h):=
    (hardyColumn_joint_measurable.ennreal_ofReal).mul (((hg.comp measurable_fst).ennreal_ofReal).pow_const (2:ℕ))
  change ∫⁻ p:ℝ×ℝ, (∫⁻ z,h z p ∂μ) ∂ν≤_
  rw [←lintegral_lintegral_swap hm.aemeasurable]
  calc
    _≤∫⁻ z,48*ENNReal.ofReal (g z)^2 ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      dsimp [h]
      rw [lintegral_mul_const _ ((hardyColumn_measurable z).ennreal_ofReal)]
      exact mul_le_mul_left (hardyColumn_lintegral_le hz) _
    _=_:=lintegral_const_mul _ (hg.ennreal_ofReal.pow_const (2:ℕ))

def weightedCSLeft (c z:ℝ):ℝ:=Real.sqrt (heatClock c z)
def weightedCSRight (c:ℝ) (g:ℝ→ℝ) (z:ℝ):ℝ:=
  Real.sqrt (Real.exp (-c*z)*Real.sqrt z)*g z

theorem weightedCSLeft_sq {c z:ℝ} (hz:0< z):
    weightedCSLeft c z^2=heatClock c z:=by
  unfold weightedCSLeft
  exact Real.sq_sqrt (heatClock_nonneg hz.le)

theorem weightedCSRight_sq {c z:ℝ} (hz:0< z) (g:ℝ→ℝ):
    weightedCSRight c g z^2=Real.exp (-c*z)*Real.sqrt z*(g z)^2:=by
  unfold weightedCSRight
  rw [mul_pow,Real.sq_sqrt (by positivity)]

theorem weightedCS_prod {c z:ℝ} (hz:0< z) (g:ℝ→ℝ):
    weightedCSLeft c z*weightedCSRight c g z=Real.exp (-c*z)*g z:=by
  unfold weightedCSLeft weightedCSRight heatClock
  have H:0< z^(-(1:ℝ)/2):=Real.rpow_pos_of_pos hz _
  rw [←mul_assoc,←Real.sqrt_mul (mul_nonneg H.le (Real.exp_nonneg _))]
  have he:z^(-(1:ℝ)/2)*Real.exp (-(c*z))*(Real.exp (-c*z)*Real.sqrt z)=Real.exp (-c*z)^2:=by
    rw [Real.sqrt_eq_rpow,show -(1:ℝ)/2= -(1/2:ℝ) by ring,Real.rpow_neg hz.le]
    rw [show -c*z= -(c*z) by ring]
    have hn:(z^(1/2:ℝ))≠0:=(Real.rpow_pos_of_pos hz _).ne'
    field_simp [hn] <;> ring
  rw [he,Real.sqrt_sq (Real.exp_nonneg _)]

theorem weightedCSLeft_memLp {c:ℝ} (hc:0< c):MemLp (weightedCSLeft c) 2 (volume.restrict (Ioi 0)):=by
  have hm:Measurable (weightedCSLeft c):=by unfold weightedCSLeft heatClock;fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (heatClock_integrable hc).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,sq_abs,weightedCSLeft_sq hz]

theorem weightedCSRight_memLp {c:ℝ} (hc:0< c) {g:ℝ→ℝ}
    (hg:Measurable g) (hg2:IntegrableOn (fun z=>g z^2) (Ioi 0)):
    MemLp (weightedCSRight c g) 2 (volume.restrict (Ioi 0)):=by
  have hm:Measurable (weightedCSRight c g):=by unfold weightedCSRight;fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have H:∀ z:ℝ,0< z→Real.exp (-c*z)*Real.sqrt z≤1+1/c:=by
    intro z hz
    have h1:Real.sqrt z≤1+z:=by nlinarith [Real.sq_sqrt hz.le,Real.sqrt_nonneg z,sq_nonneg (Real.sqrt z-1)]
    have h2:Real.exp (-c*z)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz.le)
    have h3:z*Real.exp (-c*z)≤1/c:=by
      rw [show -c*z= -(c*z) by ring,Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [one_div_mul_eq_div]
      apply (le_div_iff₀ hc).mpr
      linarith [Real.add_one_le_exp (c*z)]
    calc
      _≤ Real.exp (-c*z)*(1+z):=mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _≤_:=by linarith [h2,h3]
  apply (hg2.const_mul (1+1/c)).mono' (hm.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  change ‖‖weightedCSRight c g z‖^2‖≤_
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,weightedCSRight_sq hz]
  exact mul_le_mul_of_nonneg_right (H z hz) (sq_nonneg _)

theorem actual_weighted_Cauchy {c:ℝ} (hc:0< c) {g:ℝ→ℝ} (hg:Measurable g)
    (hg0:∀ z,0≤ g z) (hg2:IntegrableOn (fun z=>g z^2) (Ioi 0)):
    (∫ z in Ioi 0,Real.exp (-c*z)*g z)^2≤
      (Real.sqrt Real.pi/Real.sqrt c)*(∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2):=by
  have hL:=weightedCSLeft_memLp hc
  have hR:=weightedCSRight_memLp hc hg hg2
  have hLC:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedCSLeft c:=Eventually.of_forall fun _=>Real.sqrt_nonneg _
  have hRC:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedCSRight c g:=Eventually.of_forall fun z=>mul_nonneg (Real.sqrt_nonneg _) (hg0 _)
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff]) hLC hRC
    (by simpa using hL) (by simpa using hR)
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  have Hleft:(∫ z in Ioi 0,weightedCSLeft c z*weightedCSRight c g z)=
      ∫ z in Ioi 0,Real.exp (-c*z)*g z:=setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCS_prod hz g)
  rw [Hleft] at H
  have H1:(∫ z in Ioi 0,weightedCSLeft c z^(2:ℝ))=Real.sqrt Real.pi/Real.sqrt c:=by
    simp_rw [Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCSLeft_sq (c:=c) hz),heatClock_total hc]
  have H2:(∫ z in Ioi 0,weightedCSRight c g z^(2:ℝ))=
      ∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2:=by
    simp_rw [Real.rpow_two]
    exact setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCSRight_sq hz g)
  rw [H1,H2] at H
  have h0:0≤∫ z in Ioi 0,Real.exp (-c*z)*g z:=integral_nonneg fun z=>mul_nonneg (Real.exp_nonneg _) (hg0 _)
  have h20:0≤∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2:=integral_nonneg fun z=>by positivity
  calc
    _≤(Real.sqrt (Real.sqrt Real.pi/Real.sqrt c)*Real.sqrt (∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2))^2:=
      pow_le_pow_left₀ h0 H _
    _=_:=by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h20]

end
end R248.Actual

end

/-! ## R248.ActualExteriorHardy -/

@[expose] public section

/-! Combine the actual physical boundary estimates with the positive
Schur column receiver. The right exterior half of the interval Hardy
estimate is obtained in the true (t,a,z) variables. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def gShift (q:ℝ→ℂ) (z:ℝ):ℝ:=‖shiftedInput q z‖

theorem gShift_nonneg (q:ℝ→ℂ) (z:ℝ):0≤ gShift q z:=norm_nonneg _
theorem gShift_measurable {q:ℝ→ℂ} (hq:Measurable q):Measurable (gShift q):=
  ((hq.comp (measurable_const.sub measurable_id)).indicator measurableSet_Icc).norm

theorem gShift_sq_integrable {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    IntegrableOn (fun z=>gShift q z^2) (Ioi 0):=by
  have hI:IntegrableOn (fun z=>‖q (1-z)‖^2) (Icc (0:ℝ) 2):=by
    letI:IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 2):Measure ℝ):=⟨by
      rw [Measure.restrict_apply_univ,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    apply (integrable_const (M^2)).mono' (((hq.comp (measurable_const.sub measurable_id)).norm).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (hbd _) _
  apply (hI.integrable_indicator measurableSet_Icc).restrict.congr
  filter_upwards with z
  unfold gShift shiftedInput
  by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]

theorem shift_weight_integral (q:ℝ→ℂ) (c:ℝ):
    (∫ z in Ioi 0,Real.exp (-c*z)*gShift q z)=∫ z in Icc (0:ℝ) 2,Real.exp (-c*z)*‖q (1-z)‖:=by
  have H:(fun z=>Real.exp (-c*z)*gShift q z)=
      (Icc (0:ℝ) 2).indicator (fun z=>Real.exp (-c*z)*‖q (1-z)‖):=by
    funext z
    unfold gShift shiftedInput
    by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]
  rw [H,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he:Ioi (0:ℝ)∩Icc 0 2=Ioc 0 2 := by
    ext z;constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,h2.2⟩
    · rintro ⟨h1,h2⟩;exact ⟨h1,⟨h1.le,h2⟩⟩
  rw [inter_comm,he,integral_Icc_eq_integral_Ioc]

theorem sqrt_rate {a t:ℝ} (ha:0< a) (ht:0< t):
    Real.sqrt (a/(4*t))=Real.sqrt a/(2*Real.sqrt t):=by
  rw [Real.sqrt_div ha.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

def hardyExteriorConstant:ℝ:=2/(Real.sqrt Real.pi*boundaryWeightConstant)
theorem hardyExteriorConstant_pos:0 < hardyExteriorConstant:=by
  unfold hardyExteriorConstant
  have :=boundaryWeightConstant_pos
  positivity

theorem exterior_coeff_identity {t a:ℝ} (ht:0< t) (ha:0< a):
    (2*intervalPref t*a/t*Real.exp (-a^2/(4*t)))^2/
      (boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t)))*
      (Real.sqrt Real.pi/Real.sqrt (a/(4*t)))=
      hardyExteriorConstant*(a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t))):=by
  rw [intervalPref_sqrt ht,sqrt_rate ha ht]
  unfold hardyExteriorConstant
  rw [show (-3:ℝ)= -(3:ℕ) by norm_num,Real.rpow_neg ht.le,Real.rpow_natCast]
  have hsT:0< Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hsA:0< Real.sqrt a:=Real.sqrt_pos.mpr ha
  have hsπ:0< Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
  rw [show 2*(1/(2*Real.sqrt Real.pi*Real.sqrt t))*a/t*Real.exp (-a^2/(4*t))=
    a*Real.exp (-a^2/(4*t))/(Real.sqrt Real.pi*Real.sqrt t*t) by ring]
  rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt ht.le]
  field_simp [ha.ne',ht.ne',hsT.ne',hsA.ne',hsπ.ne',boundaryWeightConstant_pos.ne',Real.exp_ne_zero,Real.pi_pos.ne']
  ring_nf
  field_simp [ha.ne',ht.ne',hsT.ne',hsA.ne',hsπ.ne',boundaryWeightConstant_pos.ne',Real.exp_ne_zero,Real.pi_pos.ne']
  ring_nf
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt Real.pi_pos.le]
  ring

theorem hardyColumn_factor {a t z:ℝ} (ha:0< a) (ht:0< t) (g:ℝ→ℝ):
    hardyColumn z a t*g z^2=
      (a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t)))*
      (Real.exp (-(a/(4*t))*z)*Real.sqrt z*g z^2):=by
  unfold hardyColumn inverseGammaClock
  rw [show -(2:ℝ)-1= -3 by norm_num,
    show -(a*(a+z)/4)/t= -a^2/(4*t)+(-(a/(4*t))*z) by ring,Real.exp_add]
  ring

theorem exteriorHardy_pointwise {t a:ℝ} (ht:0< t) (ht1:t≤1) (ha:Real.sqrt t≤ a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ‖intervalHeatGrad t q (1+a)‖^2/intervalW t (1+a)≤
      hardyExteriorConstant*∫ z in Ioi 0,hardyColumn z a t*gShift q z^2:=by
  let g:=gShift q
  let c:=a/(4*t)
  let D:=2*intervalPref t*a/t*Real.exp (-a^2/(4*t))
  let W:=boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t))
  let I:=∫ z in Ioi 0, Real.exp (-c*z)*g z
  let J:=∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2
  have ha0:0< a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hc:0< c:=by dsimp [c];positivity
  have hD:0≤ D:=by dsimp [D];have :=intervalPref_pos ht;positivity
  have hW:0< W:=by dsimp [W];have :=boundaryWeightConstant_pos;positivity
  have hI:0≤ I:=integral_nonneg fun z=>mul_nonneg (Real.exp_nonneg _) (gShift_nonneg q z)
  have hg2:=gShift_sq_integrable hq hM hbd
  have hdir:=exteriorDerivative_upper ht ha hq hM hbd
  have hbound:‖intervalHeatGrad t q (1+a)‖≤ D*I:=by
    convert! hdir using 1
    dsimp [D,I,c,g]
    rw [shift_weight_integral]
    simp only [neg_div,neg_mul]
    congr 2
    congr 1
    funext z
    congr 2
    ring
  have hweight : W ≤ intervalW t (1+a):=exteriorWeight_lower ht ht1 ha
  have hCS : (I)^2 ≤ (Real.sqrt Real.pi/Real.sqrt c)*J:=
    actual_weighted_Cauchy hc (gShift_measurable hq) (gShift_nonneg q) hg2
  calc
    _≤(D*I)^2/W:=by
      apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (intervalW_pos ht _).le).trans
      exact div_le_div_of_nonneg_left (sq_nonneg _) hW hweight
    _=D^2/W*(I)^2 := by ring
    _≤ D^2/W*((Real.sqrt Real.pi/Real.sqrt c)*J):=
      mul_le_mul_of_nonneg_left hCS (div_nonneg (sq_nonneg _) hW.le)
    _=(D^2/W*(Real.sqrt Real.pi/Real.sqrt c))*J:=by ring
    _=_:=by
      rw [show D^2/W*(Real.sqrt Real.pi/Real.sqrt c)=_ from exterior_coeff_identity ht ha0]
      simp_rw [hardyColumn_factor ha0 ht (gShift q),integral_const_mul]
      dsimp [J,c,g]
      ring


theorem hardyColumn_times_gShift_integrable {t a:ℝ} (ht:0< t) (ha:0< a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    IntegrableOn (fun z=>hardyColumn z a t*gShift q z^2) (Ioi 0):=by
  let c:=a/(4*t)
  have hc:0< c:=by dsimp [c];positivity
  have hR:=weightedCSRight_memLp hc (gShift_measurable hq) (gShift_sq_integrable hq hM hbd)
  have hR2:=hR.integrable_norm_pow (by norm_num:2≠0)
  have hI:IntegrableOn (fun z=>Real.exp (-c*z)*Real.sqrt z*gShift q z^2) (Ioi 0):=by
    apply hR2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change ‖weightedCSRight c (gShift q) z‖^2=_
    rw [Real.norm_eq_abs,sq_abs,weightedCSRight_sq hz]
  apply (hI.const_mul (a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t)))).congr
  exact Eventually.of_forall fun z=>(hardyColumn_factor ha ht (gShift q)).symm

theorem exteriorHardy_lintegral_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ p:ℝ×ℝ, ENNReal.ofReal (if p.2≤1 ∧ Real.sqrt p.2≤ p.1 then
      ‖intervalHeatGrad p.2 q (1+p.1)‖^2/intervalW p.2 (1+p.1) else 0)
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))≤
      (ENNReal.ofReal hardyExteriorConstant*48)*∫⁻ z in Ioi 0,ENNReal.ofReal (gShift q z)^2:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let ν:=μ.prod μ
  let F:ℝ×ℝ→ℝ≥0∞:=fun p=>∫⁻ z in Ioi 0,ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (gShift q z)^2
  have hF:Measurable F:=by
    have hm:(Measurable (fun p:(ℝ×ℝ)×ℝ=>hardyColumn p.2 p.1.1 p.1.2)):=
      hardyColumn_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
    exact (hm.ennreal_ofReal.mul (((gShift_measurable hq).comp measurable_snd).ennreal_ofReal.pow_const (2:ℕ))).lintegral_prod_right' (ν:=μ)
  calc
    _≤∫⁻ p:ℝ×ℝ,ENNReal.ofReal hardyExteriorConstant*F p ∂ν:=by
      apply lintegral_mono_ae
      filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi)),
        ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi))] with p hp1 hp2
      by_cases H:p.2≤1∧Real.sqrt p.2≤ p.1
      · rw [if_pos H]
        have hpoint:=exteriorHardy_pointwise hp2 H.1 H.2 hq hM hbd
        apply (ENNReal.ofReal_le_ofReal hpoint).trans
        rw [ENNReal.ofReal_mul hardyExteriorConstant_pos.le]
        apply mul_le_mul_right
        have hpos:0≤ᵐ[μ] (fun z=>hardyColumn z p.1 p.2*gShift q z^2):=
          Eventually.of_forall fun z=>mul_nonneg (hardyColumn_nonneg (le_of_lt hp1) (le_of_lt hp2)) (sq_nonneg _)
        rw [ofReal_integral_eq_lintegral_ofReal (hardyColumn_times_gShift_integrable hp2 hp1 hq hM hbd) hpos]
        apply le_of_eq
        apply lintegral_congr
        intro z
        rw [ENNReal.ofReal_mul (hardyColumn_nonneg (le_of_lt hp1) (le_of_lt hp2)),ENNReal.ofReal_pow (gShift_nonneg q z)]
      · simp [H]
    _=ENNReal.ofReal hardyExteriorConstant*∫⁻ p,F p ∂ν:=lintegral_const_mul _ hF
    _≤_:=by rw [mul_assoc];exact mul_le_mul_right (hardyColumn_receiver (gShift_measurable hq)) _

end
end R248.Actual

end

/-! ## R248.ActualIntervalNear -/

@[expose] public section

/-! True near-boundary lower weight and exact reflection. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def nearWeightConstant:ℝ:=Real.exp (-1)/(2*Real.sqrt Real.pi)
theorem nearWeightConstant_pos:0 < nearWeightConstant:=by unfold nearWeightConstant;positivity

theorem intervalW_near_lower {t x:ℝ} (ht:0< t) (ht1:t≤1)
    (hxlo:-1-Real.sqrt t≤ x) (hxhi:x≤1+Real.sqrt t):
    nearWeightConstant≤ intervalW t x:=by
  let s:=Real.sqrt t
  have hs:0< s:=Real.sqrt_pos.mpr ht
  have hs1:s≤1:=by simpa [s] using Real.sqrt_le_sqrt ht1
  have hsq:s^2=t:=Real.sq_sqrt ht.le
  let u:=max (-1+s) (min 1 x)
  have hu:u≤1:=max_le (by linarith) (min_le_left _ _)
  have hul:-1+s≤ u:=le_max_left _ _
  have hux:u-x≤2*s:=by
    dsimp [u]
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith
    · linarith [min_le_right (1:ℝ) x]
  have hxu:x-u≤ s:=by
    have H:min (1:ℝ) x≤ u:=le_max_right _ _
    have HH : x-s ≤ min (1:ℝ) x:=le_min (by linarith) (by linarith)
    linarith
  have hsub : Icc (u-s) u⊆intervalI:=fun y hy=>⟨by linarith [hy.1],hy.2.trans hu⟩
  have hlow : ∀ y ∈ Icc (u-s) u,Real.exp (-1)≤ rawGaussian t x y:=by
    intro y hy
    have hd:|x-y|≤2*s:=abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have hd2:(x-y)^2≤4*t:=by
      rw [←sq_abs (x-y)]
      calc
        _≤(2*s)^2:=pow_le_pow_left₀ (abs_nonneg _) hd _
        _=4*t:=by rw [mul_pow,hsq];norm_num
    unfold rawGaussian
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0<4*t)).mpr
    linarith
  have hI:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have hM : s*Real.exp (-1) ≤ postMoment t 0 x:=by
    unfold postMoment
    simp only [pow_zero,one_mul]
    calc
      _=(∫ _ in Icc (u-s) u,Real.exp (-1)):=by
        rw [integral_const,Measure.real,Measure.restrict_apply_univ,volume_Icc,
          show u-(u-s)=s by ring,ENNReal.toReal_ofReal hs.le,smul_eq_mul]
      _≤∫ y in Icc (u-s) u,rawGaussian t x y:=by
        apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact eNorm_ne_top))
          (hI.mono_set hsub) measurableSet_Icc hlow
      _≤_:=setIntegral_mono_set hI (Eventually.of_forall fun y=>(rawGaussian_pos t x y).le) (Eventually.of_forall hsub)
  unfold intervalW
  apply le_trans _ (mul_le_mul_of_nonneg_left hM (intervalPref_pos ht).le)
  unfold nearWeightConstant
  rw [intervalPref_sqrt ht]
  apply le_of_eq
  dsimp [s]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne'] <;> ring

theorem interval_reflect_integral (h:ℝ→ℂ):
    ∫ y in intervalI,h y=∫ y in intervalI,h (-y):=by
  have H:=integral_neg_eq_self (intervalI.indicator h) volume
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)] at H
  rw [←H]
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with y
  have he:-y∈intervalI↔y∈intervalI:=by
    change -1≤ -y ∧ -y≤1 ↔ -1≤ y ∧ y≤1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hy:y∈intervalI
  · simp [hy,he.mpr hy]
  · simp [hy,show -y∉intervalI from fun h=>hy (he.mp h)]

theorem interval_reflect_integral_real (h:ℝ→ℝ):
    ∫ y in intervalI,h y=∫ y in intervalI,h (-y):=by
  have H:=interval_reflect_integral (fun y=>(h y:ℂ))
  rw [integral_complex_ofReal,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

theorem intervalW_reflect (t x:ℝ):intervalW t (-x)=intervalW t x:=by
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  rw [interval_reflect_integral_real (rawGaussian t (-x))]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold rawGaussian
  rw [show (-x-(-y))^2=(x-y)^2 by ring]

theorem intervalHeatGrad_reflect (t x:ℝ) (q:ℝ→ℂ):
    intervalHeatGrad t q (-x)= -intervalHeatGrad t (fun y=>q (-y)) x:=by
  unfold intervalHeatGrad
  rw [interval_reflect_integral (fun y=>(((y-(-x))/(2*t)*rawGaussian t (-x) y:ℝ):ℂ)*q y)]
  rw [←mul_neg,←integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold rawGaussian
  rw [show (-x-(-y))^2=(x-y)^2 by ring,show -y-(-x)= -(y-x) by ring]
  push_cast
  ring

end
end R248.Actual

end

/-! ## R248.ActualIntervalEnergy -/

@[expose] public section

/-! Actual dimension-one Euclidean heat gradient energy, via the
measure-preserving single-coordinate product model already proved in R245. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def oneCoord:MeasurableEquiv (R245.HeatSpace 1) ℝ:=
  MeasurableEquiv.funUnique (Fin 1) ℝ

theorem oneCoord_measurePreserving:MeasurePreserving oneCoord volume volume:=
  volume_preserving_funUnique (Fin 1) ℝ

theorem oneCoord_apply (y:R245.HeatSpace 1):oneCoord y=y 0:=by
  have h:default=(0:Fin 1):=Subsingleton.elim _ _
  change y default=y 0
  rw [h]

theorem oneCoord_symm_apply (x:ℝ) (j:Fin 1):oneCoord.symm x j=x:=rfl

def oneInput (q:ℝ→ℂ) (y:R245.HeatSpace 1):ℂ:=(intervalI.indicator q) (oneCoord y)

theorem oneInput_measurable {q:ℝ→ℂ} (hq:Measurable q):Measurable (oneInput q):=
  (hq.indicator measurableSet_Icc).comp oneCoord.measurable

theorem oneInput_integrable {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    Integrable (oneInput q):=by
  have hI:IntegrableOn q intervalI:=by
    letI:IsFiniteMeasure (volume.restrict intervalI:Measure ℝ):=⟨by
      rw [Measure.restrict_apply_univ,intervalI,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const M).mono' hq.aestronglyMeasurable (Eventually.of_forall hbd)
  exact (oneCoord_measurePreserving.integrable_comp_emb oneCoord.measurableEmbedding).mpr
    (hI.integrable_indicator measurableSet_Icc)

theorem oneHeat1_eq (t x y:ℝ):R245.heat1 t x y=intervalPref t*rawGaussian t x y:=by
  unfold R245.heat1 intervalPref rawGaussian
  rw [one_div,show (y-x)^2=(x-y)^2 by ring]

theorem oneInput_gradient_eq (t x:ℝ) (q:ℝ→ℂ):
    R245.heatGrad t (oneInput q) 0 (oneCoord.symm x)=intervalHeatGrad t q x:=by
  unfold R245.heatGrad
  have he:(fun y:R245.HeatSpace 1=>((((y 0)-(oneCoord.symm x) 0)/(2*t))*R245.heatKernel 1 t (oneCoord.symm x) y:ℝ)*oneInput q y)=
      fun y:R245.HeatSpace 1=>(((((oneCoord y)-x)/(2*t))*R245.heat1 t x (oneCoord y):ℝ):ℂ)*(intervalI.indicator q) (oneCoord y):=by
    funext y
    simp only [R245.heatKernel,Fin.prod_univ_one,oneCoord_apply,oneCoord_symm_apply,oneInput]
  rw [he,oneCoord_measurePreserving.integral_comp oneCoord.measurableEmbedding (fun y:ℝ=>((((y-x)/(2*t))*R245.heat1 t x y:ℝ):ℂ)*(intervalI.indicator q) y)]
  unfold intervalHeatGrad
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [oneHeat1_eq]
  by_cases hy:y∈intervalI
  · simp only [indicator_of_mem hy,Complex.ofReal_mul];ring
  · simp [indicator_of_notMem hy]

theorem oneInput_gradient_energy_eq (t x:ℝ) (q:ℝ→ℂ):
    R245.heatGradSq t (oneInput q) (oneCoord.symm x)=‖intervalHeatGrad t q x‖^2:=by
  rw [R245.heatGradSq,Fin.sum_univ_one,oneInput_gradient_eq]

set_option maxHeartbeats 1600000 in
theorem intervalGradSq_joint_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>‖intervalHeatGrad p.1 q p.2‖^2):=by
  let F : ℝ×ℝ → ℝ×R245.HeatSpace 1:=fun p=>(p.1,oneCoord.symm p.2)
  let G : ℝ×R245.HeatSpace 1 → ℝ:=fun p=>R245.heatGradSq p.1 (oneInput q) p.2
  have hF:Measurable F:=measurable_fst.prodMk (oneCoord.symm.measurable.comp measurable_snd)
  have hG:Measurable G:=R245.heatGradSq_joint_measurable (oneInput_measurable hq)
  have he:G ∘ F = (fun p:ℝ×ℝ=>‖intervalHeatGrad p.1 q p.2‖^2):=funext fun p=>oneInput_gradient_energy_eq p.1 p.2 q
  rw [←he]
  exact hG.comp hF

def intervalInputEnergy (q:ℝ→ℂ):ℝ≥0∞:=∫⁻ y in intervalI,ENNReal.ofReal ‖q y‖^2

theorem oneInput_energy_eq (q:ℝ→ℂ):R245.complexInputEnergy 2 (oneInput q)=intervalInputEnergy q:=by
  unfold R245.complexInputEnergy intervalInputEnergy
  have H:(fun y:R245.HeatSpace 1=>‖oneInput q y‖ₑ^(2:ℝ))=
      fun y=>ENNReal.ofReal ‖(intervalI.indicator q) (oneCoord y)‖^2:=by
    funext y
    rw [oneInput,←ofReal_norm,ENNReal.rpow_two]
  rw [H,oneCoord_measurePreserving.lintegral_comp_emb oneCoord.measurableEmbedding (fun y:ℝ=>ENNReal.ofReal ‖intervalI.indicator q y‖^2),←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  apply lintegral_congr
  intro y
  by_cases hy:y∈intervalI <;> simp [hy]

theorem true_interval_grad_energy {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,ENNReal.ofReal (‖intervalHeatGrad t q x‖^2)≤
      (1/2:ℝ≥0∞)*intervalInputEnergy q:=by
  have H:=R245.heat_l2_upper_l1 (d:=1) 0 (by norm_num) (oneInput_integrable hq hM hbd) (oneInput_measurable hq)
  rw [R245.aperture_energy_equal 0 (by norm_num) (oneInput_measurable hq),oneInput_energy_eq] at H
  convert! H using 1
  apply lintegral_congr
  intro t
  rw [←oneCoord_measurePreserving.symm.lintegral_comp_emb oneCoord.symm.measurableEmbedding (fun y=>ENNReal.ofReal (R245.heatGradSq t (oneInput q) y))]
  apply lintegral_congr
  intro x
  rw [oneInput_gradient_energy_eq]

end
end R248.Actual

end

/-! ## R248.ActualIntervalHardyFull -/

@[expose] public section

/-! Combine the true right/left exteriors, near region and all-time
unweighted heat energy. This is the manuscript's interval Hardy bound
for actual bounded measurable complex inputs. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem intervalInputEnergy_gShift (q:ℝ→ℂ):
    ∫⁻ z in Ioi 0,ENNReal.ofReal (gShift q z)^2=intervalInputEnergy q:=by
  have H:(fun z=>ENNReal.ofReal (gShift q z)^2)=
      (Icc (0:ℝ) 2).indicator (fun z=>ENNReal.ofReal ‖q (1-z)‖^2):=by
    funext z
    unfold gShift shiftedInput
    by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]
  rw [H,lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he:Icc (0:ℝ) 2∩Ioi 0=Ioc 0 2:=by
    ext z;constructor
    · rintro ⟨h1,h2⟩;exact ⟨h2,h1.2⟩
    · rintro ⟨h1,h2⟩;exact ⟨⟨h1.le,h2⟩,h1⟩
  rw [he,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  unfold intervalInputEnergy
  rw [←lintegral_indicator measurableSet_Icc,←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  rw [←lintegral_sub_left_eq_self (intervalI.indicator (fun y=>ENNReal.ofReal ‖q y‖^2)) 1]
  apply lintegral_congr
  intro z
  have he:1-z∈intervalI↔z∈Icc (0:ℝ) 2:=by
    change (-1:ℝ)≤1-z ∧ 1-z≤1 ↔ 0≤ z∧z≤2
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:z∈Icc (0:ℝ) 2
  · simp [h,he.mpr h]
  · simp [h,show 1-z∉intervalI from fun hz=>h (he.mp hz)]

theorem intervalInputEnergy_reflect (q:ℝ→ℂ):intervalInputEnergy (fun y=>q (-y))=intervalInputEnergy q:=by
  unfold intervalInputEnergy
  rw [←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc),
    ←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  rw [←lintegral_neg_eq_self (intervalI.indicator (fun y=>ENNReal.ofReal ‖q y‖^2))]
  apply lintegral_congr
  intro y
  have he:-y∈intervalI↔y∈intervalI:=by
    change -1≤ -y ∧ -y≤1 ↔ -1≤ y ∧ y≤1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hy:y∈intervalI
  · simp [hy,he.mpr hy]
  · simp [hy,show -y∉intervalI from fun h=>hy (he.mp h)]

theorem intervalW_joint_measurable:
    Measurable (fun p:ℝ×ℝ=>intervalW p.1 p.2):=by
  have hm:Measurable (fun p:(ℝ×ℝ)×ℝ=>rawGaussian p.1.1 p.1.2 p.2):=by unfold rawGaussian;fun_prop
  have hpre:Measurable (fun p:ℝ×ℝ=>intervalPref p.1):=by unfold intervalPref;fun_prop
  have hi:Measurable (fun p:ℝ×ℝ=>∫ y in intervalI,rawGaussian p.1 p.2 y):=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  exact hpre.mul hi

def intervalHardyDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (‖intervalHeatGrad t q x‖^2/intervalW t x)

theorem intervalHardyDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>intervalHardyDensity q p.1 p.2):=
  ((intervalGradSq_joint_measurable hq).div intervalW_joint_measurable).ennreal_ofReal

def rightRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ 1+Real.sqrt t≤ x then intervalHardyDensity q t x else 0

def leftRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ x≤ -1-Real.sqrt t then intervalHardyDensity q t x else 0

def nearRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ -1-Real.sqrt t≤ x ∧ x≤1+Real.sqrt t then intervalHardyDensity q t x else 0

theorem rightRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>rightRegionDensity q p.1 p.2):=by
  unfold rightRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (measurable_const.add (Real.continuous_sqrt.measurable.comp measurable_fst)) measurable_snd)

theorem leftRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>leftRegionDensity q p.1 p.2):=by
  unfold leftRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (measurable_const.sub (Real.continuous_sqrt.measurable.comp measurable_fst)))

theorem nearRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>nearRegionDensity q p.1 p.2):=by
  unfold nearRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le (measurable_const.sub (Real.continuous_sqrt.measurable.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.add (Real.continuous_sqrt.measurable.comp measurable_fst))))

theorem intervalHardyDensity_split_le (q:ℝ→ℂ) (t x:ℝ):
    (if t≤1 then intervalHardyDensity q t x else 0)≤
      nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x:=by
  by_cases ht:t≤1
  · rw [if_pos ht]
    by_cases hR:1+Real.sqrt t≤ x
    · have h:rightRegionDensity q t x=intervalHardyDensity q t x:=if_pos ⟨ht,hR⟩
      rw [h];exact le_trans (le_add_self) (le_add_right le_rfl)
    · by_cases hL:x≤ -1-Real.sqrt t
      · rw [leftRegionDensity,if_pos ⟨ht,hL⟩];exact le_add_left le_rfl
      · rw [nearRegionDensity,if_pos ⟨ht,(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩]
        exact le_trans le_self_add le_self_add
  · simp [ht]

theorem rightRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,rightRegionDensity q t x≤
      (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy q:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let F:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (if p.2≤1∧Real.sqrt p.2≤ p.1 then
      ‖intervalHeatGrad p.2 q (1+p.1)‖^2/intervalW p.2 (1+p.1) else 0)
  have hm:Measurable F:=by
    have h:(fun p:ℝ×ℝ=>rightRegionDensity q p.2 (1+p.1))=F:=by
      funext p
      unfold rightRegionDensity F intervalHardyDensity
      by_cases H:p.2≤1∧Real.sqrt p.2≤ p.1
      · have H':p.2≤1∧1+Real.sqrt p.2≤1+p.1:=⟨H.1,by linarith [H.2]⟩
        simp [H,H']
      · have H':¬(p.2≤1∧1+Real.sqrt p.2≤1+p.1):=fun h=>H ⟨h.1,by linarith [h.2]⟩
        simp [H,H']
    rw [←h]
    exact (rightRegionDensity_measurable hq).comp (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have HP:=exteriorHardy_lintegral_bound hq hM hbd
  change (∫⁻ p:ℝ×ℝ,F p ∂(μ.prod μ))≤_ at HP
  rw [lintegral_prod_symm _ hm.aemeasurable,intervalInputEnergy_gShift] at HP
  apply le_trans _ HP
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have H:∫⁻ x:ℝ,rightRegionDensity q t x=∫⁻ a:ℝ,rightRegionDensity q t (1+a):=
    (lintegral_add_left_eq_self (rightRegionDensity q t) 1).symm
  rw [H,←lintegral_indicator measurableSet_Ioi]
  apply le_of_eq
  apply lintegral_congr
  intro a
  unfold rightRegionDensity F intervalHardyDensity
  by_cases h:t≤1∧Real.sqrt t≤ a
  · have ha:0< a:=(Real.sqrt_pos.mpr ht).trans_le h.2
    simp [h,show t≤1∧1+Real.sqrt t≤1+a from ⟨h.1,by linarith [h.2]⟩,show a∈Ioi (0:ℝ) from ha]
  · have hn:¬(t≤1∧1+Real.sqrt t≤1+a):=fun hh=>h ⟨hh.1,by linarith [hh.2]⟩
    by_cases hA:a∈Ioi (0:ℝ) <;> simp [h,hn,hA]

theorem leftRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,leftRegionDensity q t x≤
      (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy q:=by
  have H:=rightRegionDensity_bound (hq.comp measurable_neg) hM (fun y=>hbd (-y))
  change (∫⁻ t in Ioi 0,∫⁻ x:ℝ,rightRegionDensity (fun y=>q (-y)) t x)≤
    (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy (fun y=>q (-y)) at H
  rw [intervalInputEnergy_reflect] at H
  apply le_trans _ H
  apply lintegral_mono
  intro t
  change (∫⁻ x:ℝ,leftRegionDensity q t x)≤∫⁻ x:ℝ,rightRegionDensity (fun y=>q (-y)) t x
  rw [←lintegral_neg_eq_self (leftRegionDensity q t)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  unfold leftRegionDensity rightRegionDensity intervalHardyDensity
  have he:t≤1∧-x≤ -1-Real.sqrt t↔t≤1∧1+Real.sqrt t≤ x:=by
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  by_cases ht:t≤1∧1+Real.sqrt t≤ x
  · rw [if_pos (he.mpr ht),if_pos ht,intervalHeatGrad_reflect,intervalW_reflect,norm_neg]
  · rw [if_neg (fun h=>ht (he.mp h)),if_neg ht]

theorem nearRegionDensity_pointwise_le (q:ℝ→ℂ) {t:ℝ} (ht:0< t) (x:ℝ):
    nearRegionDensity q t x≤ ENNReal.ofReal (nearWeightConstant⁻¹)*ENNReal.ofReal (‖intervalHeatGrad t q x‖^2):=by
  unfold nearRegionDensity intervalHardyDensity
  by_cases hx:t≤1∧-1-Real.sqrt t≤ x∧x≤1+Real.sqrt t
  · rw [if_pos hx,←ENNReal.ofReal_mul (inv_nonneg.mpr nearWeightConstant_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ nearWeightConstant_pos (intervalW_near_lower ht hx.1 hx.2.1 hx.2.2)) (sq_nonneg _)
  · rw [if_neg hx];exact zero_le

theorem nearRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,nearRegionDensity q t x≤
      ENNReal.ofReal nearWeightConstant⁻¹*(1/2:ℝ≥0∞)*intervalInputEnergy q:=by
  let G:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖intervalHeatGrad p.1 q p.2‖^2)
  let C:=ENNReal.ofReal nearWeightConstant⁻¹
  have hG:Measurable G:=(intervalGradSq_joint_measurable hq).ennreal_ofReal
  have hMG:Measurable (fun t:ℝ=>∫⁻ x:ℝ,G (t,x)):=hG.lintegral_prod_right' (ν:=volume)
  have H:=true_interval_grad_energy hq hM (hbd:=hbd)
  have he:∀ t:ℝ,(∫⁻ x:ℝ,C*G (t,x))=C*(∫⁻ x:ℝ,G (t,x)):=fun t=>
    lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
  calc
    _≤∫⁻ t in Ioi 0,∫⁻ x:ℝ,C*G (t,x):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact lintegral_mono (nearRegionDensity_pointwise_le q ht)
    _=C*∫⁻ t in Ioi 0,∫⁻ x:ℝ,G (t,x):=by simp_rw [he,lintegral_const_mul _ hMG]
    _≤_:=by change C*∫⁻ t in Ioi 0,∫⁻ x:ℝ,ENNReal.ofReal (‖intervalHeatGrad t q x‖^2)≤_;rw [mul_assoc];exact mul_le_mul_right H _

theorem true_interval_hardy {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M):
    ∫⁻ t in Ioc 0 1,∫⁻ x:ℝ,intervalHardyDensity q t x≤
      (ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)*intervalInputEnergy q:=by
  -- Use the actual nonnegative partition of the time-space domain.
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hS:Ioc (0:ℝ) 1=Iic 1∩Ioi 0:=by ext t;simp [and_comm]
  rw [hS,←Measure.restrict_restrict measurableSet_Iic,←lintegral_indicator measurableSet_Iic]
  calc
    _≤∫⁻ t,∫⁻ x:ℝ,(nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x) ∂volume ∂μ:=by
      apply lintegral_mono
      intro t
      by_cases H:t≤1
      · rw [indicator_of_mem (show t∈Iic (1:ℝ) from H)]
        apply lintegral_mono
        intro x
        simpa [H] using intervalHardyDensity_split_le q t x
      · rw [indicator_of_notMem (show t∉Iic (1:ℝ) from H)]
        exact zero_le
    _=(∫⁻ t,∫⁻ x:ℝ,nearRegionDensity q t x ∂volume ∂μ)+
      (∫⁻ t,∫⁻ x:ℝ,rightRegionDensity q t x ∂volume ∂μ)+
      (∫⁻ t,∫⁻ x:ℝ,leftRegionDensity q t x ∂volume ∂μ):=by
      have hn:=nearRegionDensity_measurable hq
      have hr:=rightRegionDensity_measurable hq
      have hl:=leftRegionDensity_measurable hq
      have hN:Measurable (fun t:ℝ=>∫⁻ x:ℝ,nearRegionDensity q t x):=hn.lintegral_prod_right' (ν:=volume)
      have hR:Measurable (fun t:ℝ=>∫⁻ x:ℝ,rightRegionDensity q t x):=hr.lintegral_prod_right' (ν:=volume)
      have hL:Measurable (fun t:ℝ=>∫⁻ x:ℝ,leftRegionDensity q t x):=hl.lintegral_prod_right' (ν:=volume)
      have H:∀ t:ℝ,(∫⁻ x:ℝ,(nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x))=
          (∫⁻ x:ℝ,nearRegionDensity q t x)+(∫⁻ x:ℝ,rightRegionDensity q t x)+(∫⁻ x:ℝ,leftRegionDensity q t x):=by
        intro t
        have hNL:(Measurable (nearRegionDensity q t)):=
          hn.comp (measurable_const.prodMk measurable_id)
        have hRL:(Measurable (rightRegionDensity q t)):=
          hr.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_add_left (hNL.fun_add hRL),lintegral_add_left hNL]
      simp_rw [H,lintegral_add_left (hN.fun_add hR),lintegral_add_left hN]
    _≤_:=by
      have hN:=nearRegionDensity_bound hq hM hbd
      have hR:=rightRegionDensity_bound hq hM hbd
      have hL:=leftRegionDensity_bound hq hM hbd
      exact (add_le_add (add_le_add hN hR) hL).trans (by ring_nf;exact le_rfl)

end
end R248.Actual

end

/-! ## R248.ActualIntervalDerivatives -/

@[expose] public section

/-! True derivatives of the interval heat numerator and weight, and the
posterior ratio. Used to instantiate weighted integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem oneInput_heat_eq {t:ℝ} (ht:0< t) (x:ℝ) (q:ℝ→ℂ):
    R245.heatP t (oneInput q) (oneCoord.symm x)=intervalHeat t q x:=by
  rw [R245.heatP,if_neg ht.ne']
  have he:(fun y:R245.HeatSpace 1=>(R245.heatKernel 1 t (oneCoord.symm x) y:ℂ)*oneInput q y)=
      fun y=>(R245.heat1 t x (oneCoord y):ℂ)*(intervalI.indicator q) (oneCoord y):=by
    funext y
    simp only [R245.heatKernel,Fin.prod_univ_one,oneCoord_apply,oneCoord_symm_apply,oneInput]
  rw [he,oneCoord_measurePreserving.integral_comp oneCoord.measurableEmbedding
    (fun y:ℝ=>(R245.heat1 t x y:ℂ)*(intervalI.indicator q) y)]
  unfold intervalHeat
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [oneHeat1_eq]
  by_cases hy:y∈intervalI
  · simp only [indicator_of_mem hy,Complex.ofReal_mul];ring
  · simp [indicator_of_notMem hy]

theorem oneCoord_coordLine (x h:ℝ):
    R245.coordLine (oneCoord.symm x) 0 h=oneCoord.symm (x+h):=by
  funext j
  rw [show j=(0:Fin 1) from Subsingleton.elim _ _,R245.coordLine_same,oneCoord_symm_apply,oneCoord_symm_apply]

theorem intervalHeat_hasDerivAt {t:ℝ} (ht:0< t) {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,‖q y‖≤ M) (x:ℝ):
    HasDerivAt (intervalHeat t q) (intervalHeatGrad t q x) x:=by
  have H:=R245.heatP_actual_coord_deriv t ht (oneInput_integrable hq hM hbd) (oneCoord.symm x) 0
  have he:(fun h=>R245.heatP t (oneInput q) (R245.coordLine (oneCoord.symm x) 0 h))=fun h=>intervalHeat t q (x+h):=by
    funext h;rw [oneCoord_coordLine,oneInput_heat_eq ht]
  rw [he,oneInput_gradient_eq] at H
  have H':=H.scomp_of_eq x ((hasDerivAt_id x).sub_const x) (by simp)
  simpa [Function.comp_def] using H'

def intervalHeatReal (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalPref t*∫ y in intervalI,rawGaussian t x y*q y
def intervalHeatGradReal (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalPref t*∫ y in intervalI,((y-x)/(2*t)*rawGaussian t x y)*q y

theorem intervalHeatReal_eq (t x:ℝ) (q:ℝ→ℝ):
    intervalHeat t (fun y=>(q y:ℂ)) x=(intervalHeatReal t q x:ℂ):=by
  unfold intervalHeat intervalHeatReal
  simp only [←Complex.ofReal_mul,integral_complex_ofReal]

theorem intervalHeatGradReal_eq (t x:ℝ) (q:ℝ→ℝ):
    intervalHeatGrad t (fun y=>(q y:ℂ)) x=(intervalHeatGradReal t q x:ℂ):=by
  unfold intervalHeatGrad intervalHeatGradReal
  simp only [←Complex.ofReal_mul,integral_complex_ofReal]

theorem intervalHeatReal_hasDerivAt {t:ℝ} (ht:0< t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,|q y|≤ M) (x:ℝ):
    HasDerivAt (intervalHeatReal t q) (intervalHeatGradReal t q x) x:=by
  have H:=intervalHeat_hasDerivAt ht (Complex.measurable_ofReal.comp hq) hM
    (fun y=>by simpa [Complex.norm_real,Real.norm_eq_abs] using hbd y) x
  have Hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H
  have he:(fun y=>Complex.reCLM (intervalHeat t (fun z=>(q z:ℂ)) y))=intervalHeatReal t q:=by
    funext y;rw [intervalHeatReal_eq];simp
  change HasDerivAt (fun y=>Complex.reCLM (intervalHeat t (fun z=>(q z:ℂ)) y)) (Complex.reCLM (intervalHeatGrad t (fun z=>(q z:ℂ)) x)) x at Hre
  rw [he,intervalHeatGradReal_eq] at Hre
  simpa using Hre

def intervalScore (t x:ℝ):ℝ:=(postMean t x-x)/(2*t)
def intervalW1 (t x:ℝ):ℝ:=intervalW t x*intervalScore t x
def intervalW2 (t x:ℝ):ℝ:=intervalW t x*((intervalScore t x)^2-posteriorCurvature t x)

theorem intervalW_hasDerivAt {t:ℝ} (ht:0< t) (x:ℝ):
    HasDerivAt (intervalW t) (intervalW1 t x) x:=by
  have H:=(postMoment_hasDerivAt ht 0 x).const_mul (intervalPref t)
  convert! H using 1
  unfold intervalW1 intervalScore intervalW postMean
  field_simp [(postMoment_zero_pos t x).ne',ht.ne'] <;> ring

theorem intervalScore_hasDerivAt {t:ℝ} (ht:0< t) (x:ℝ):
    HasDerivAt (intervalScore t) (-posteriorCurvature t x) x:=by
  have H:=((postMean_hasDerivAt ht x).sub (hasDerivAt_id x)).div_const (2*t)
  convert! H using 1 <;> try rfl
  unfold posteriorCurvature
  field_simp [ht.ne'] <;> ring

theorem intervalW1_hasDerivAt {t:ℝ} (ht:0< t) (x:ℝ):
    HasDerivAt (intervalW1 t) (intervalW2 t x) x:=by
  have H:=(intervalW_hasDerivAt ht x).mul (intervalScore_hasDerivAt ht x)
  convert! H using 1
  unfold intervalW1 intervalW2
  ring

def intervalPosterior (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=intervalHeatReal t q x/intervalW t x
def intervalPosteriorDeriv (t:ℝ) (q:ℝ→ℝ) (x:ℝ):ℝ:=
  intervalHeatGradReal t q x/intervalW t x-intervalScore t x*intervalPosterior t q x

theorem intervalPosterior_hasDerivAt {t:ℝ} (ht:0< t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤ M) (hbd:∀ y,|q y|≤ M) (x:ℝ):
    HasDerivAt (intervalPosterior t q) (intervalPosteriorDeriv t q x) x:=by
  have H:=(intervalHeatReal_hasDerivAt ht hq hM hbd x).div (intervalW_hasDerivAt ht x) (intervalW_pos ht x).ne'
  convert! H using 1
  unfold intervalPosteriorDeriv intervalPosterior intervalW1
  field_simp [(intervalW_pos ht x).ne'] <;> ring

theorem intervalW1_div (t x:ℝ) (ht:0< t):intervalW1 t x/intervalW t x=intervalScore t x:=by
  unfold intervalW1;field_simp [(intervalW_pos ht x).ne']

theorem intervalW2_ident (t x:ℝ) (ht:0< t):
    (intervalW1 t x)^2/intervalW t x-intervalW2 t x=intervalW t x*posteriorCurvature t x:=by
  unfold intervalW1 intervalW2
  field_simp [(intervalW_pos ht x).ne'] <;> ring

theorem intervalPosterior_grad_product (t x:ℝ) (ht:0< t) (q:ℝ→ℝ):
    intervalW1 t x*intervalPosterior t q x+intervalW t x*intervalPosteriorDeriv t q x=
      intervalHeatGradReal t q x:=by
  unfold intervalPosteriorDeriv intervalW1
  field_simp [(intervalW_pos ht x).ne'] <;> ring

end
end R248.Actual

end
