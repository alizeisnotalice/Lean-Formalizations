module

public import Gap.Selection.WeakMajorantNorm

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery

theorem weakMajorant_heat_square :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
      SmoothPair ρ A → ∀ (ν : Measure (Amb n)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) → WeakMajorant ν A → ν.real univ ≤ 25/9 →
      ∀ p ≥ 3, ∀ t > 0, t ≤ 1 →
      ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → (∀ y, ‖y‖ = Real.sqrt n → |f y| ≤ 2) →
      (∫ x, heatApply (kernel n) t f x ^ 2 ∂ν) ≤
        D * p^(7/8 : ℝ) / Real.sqrt t * (∫ x, f x ^ 2 ∂round n)^(1-1/p : ℝ) := by
  obtain ⟨C,hC,h⟩ := weakMajorant_p_norm
  refine ⟨4*Real.exp (3/2)*C, by positivity,?_⟩
  intro n hn ρ A hPair ν hFinite hν hGen hMass p hp t ht ht₁ f hf hf₂
  have hn₀ : 0 < n := by omega
  let W := firstVariationDensity ν 1
  have hW : Continuous W := (firstVariationDensity_smooth hn₀ hν zero_lt_one).continuous
  have hW₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W x :=
    firstVariationDensity_nonneg hn₀ hν zero_lt_one hx
  let e := Real.exp (3/2) / Real.sqrt t
  have he : 0 ≤ e := by positivity
  have hcompar (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      firstVariationDensity ν t x ≤ e*W x := by
    exact weakMajorant_heat_le hn₀ hPair hν hGen hx ht ht₁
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
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h n hn ρ A hPair ν hν hGen hMass p
        (by linarith)) (by positivity)) he
    _ = _ := by unfold e; ring

private theorem trace_power_budget {D p t U E : ℝ} (hD : 0 ≤ D) (hp : 3 ≤ p)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hU : 0 ≤ U) (hE : 0 ≤ E) (hUE : U ≤ 2*t*E) :
    D * p^(7/8 : ℝ)/Real.sqrt t * U^(1-1/p : ℝ) ≤
      (2*D*p^(7/8 : ℝ)*E^(1-1/p : ℝ))*t^(1/6 : ℝ) := by
  let a := (1-1/p : ℝ)
  have hp₀ : 0 < p := by linarith
  have ha : 2/3 ≤ a := by
    have h := (div_le_div_iff₀ hp₀ (by norm_num : (0:ℝ)<3)).mpr
      (by nlinarith only [hp] : (1:ℝ)*3 ≤ 1*p)
    unfold a
    linarith
  have ha₀ : 0 ≤ a := by linarith
  have ha₁ : a ≤ 1 := by unfold a; exact sub_le_self _ (by positivity)
  have h2 : (2:ℝ)^a ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha₁
      _ = _ := Real.rpow_one _
  have hPow : t^a / Real.sqrt t ≤ t^(1/6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv,← Real.rpow_neg ht.le,← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
  have hP : 0 ≤ D*p^(7/8:ℝ) := by positivity
  have hEt : 0 ≤ E^a := Real.rpow_nonneg hE _
  change D * p^(7/8 : ℝ)/Real.sqrt t * U^a ≤ (2*D*p^(7/8 : ℝ)*E^a)*t^(1/6 : ℝ)
  calc
    _ ≤ D*p^(7/8:ℝ)/Real.sqrt t * (2*t*E)^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU hUE ha₀) (by positivity)
    _ = (D*p^(7/8:ℝ)*E^a) * ((2:ℝ)^a*(t^a/Real.sqrt t)) := by
      rw [Real.mul_rpow (by positivity) hE, Real.mul_rpow (by norm_num) ht.le]
      ring
    _ ≤ (D*p^(7/8:ℝ)*E^a) * (2*t^(1/6:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2 hPow (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

private theorem dyadic_heat_trace_geometric {V : Type*} [NormedAddCommGroup V] {u : ℝ → V}
    {B : ℝ} (hB : 0 ≤ B) (hZero : ContinuousWithinAt u (Ici 0) 0)
    (hStep : ∀ t > 0, t ≤ 1 → ‖u t - u (2*t)‖ ≤ B*t^(1/12:ℝ)) :
    ‖u 0 - u 1‖ ≤ B/(1-(2:ℝ)^(-1/12:ℝ)) := by
  let q := (2:ℝ)^(-1/12:ℝ)
  have hq : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hTime : Tendsto (fun k : ℕ => (1:ℝ)/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hLim : Tendsto (fun k : ℕ => u (1/2^k)) atTop (𝓝 (u 0)) :=
    (show Tendsto u (𝓝[Ici (0:ℝ)] 0) (𝓝 (u 0)) from hZero).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hTime, Eventually.of_forall fun k => mem_Ici.mpr (by positivity)⟩)
  have hBnd (k : ℕ) :
      ‖u (1/(2:ℝ)^(k+1)) - u (1/(2:ℝ)^k)‖ ≤ B * q^k := by
    let t := (1:ℝ)/2^(k+1)
    have ht : 0 < t := by unfold t; positivity
    have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have h2t : 2*t = (1:ℝ)/2^k := by
      unfold t
      rw [pow_succ]
      ring
    have he : t^(1/12:ℝ) = q^(k+1) := by
      unfold t q
      rw [one_div, Real.inv_rpow (by positivity : 0 ≤ (2:ℝ)^(k+1)),
        ← Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^(k+1)),
        ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),
        mul_comm (((k+1 : ℕ) : ℝ)),
        Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
      norm_num
    have h := hStep t ht ht₁
    rw [h2t,he,pow_succ] at h
    apply h.trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hq₁.le
  simpa only [pow_zero, div_one] using norm_sub_limit_of_geometric_steps hLim hB hq hq₁ hBnd

theorem weakMajorant_trace :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
      SmoothPair ρ A → ∀ (ν : Measure (Amb n)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) → WeakMajorant ν A → ν.real univ ≤ 25/9 →
      ∀ p ≥ 3, ∀ f : Amb n → ℝ,
      ContDiff ℝ ∞ f → (∀ y, ‖y‖ = Real.sqrt n → |f y| ≤ 1) →
      (∫ x, f x ^ 2 ∂ν) ≤
        C * p^(7/8 : ℝ) * ((∫ x, f x ^ 2 ∂round n) +
          ∫ x, ‖gradS f x‖ ^ 2 ∂round n)^(1-1/p : ℝ) := by
  obtain ⟨D,hD,hShort⟩ := weakMajorant_heat_square
  let q := (2:ℝ)^(-1/12:ℝ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let Q := 1+(1-q)⁻¹
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨2*D*Q^2, by positivity,?_⟩
  intro n hn ρ A hPair ν hFinite hν hGen hMass p hp f hf hf₁
  have hn₀ : 0 < n := by omega
  let hK := actual_heat_kernel hn₀
  let P := heatApply (kernel n)
  let u := finiteHeatLp hν hK hf
  let m := ∫ x, f x^2 ∂round n
  let e := ∫ x, ‖gradS f x‖^2 ∂round n
  let E := m+e
  let a := (1-1/p:ℝ)
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := add_nonneg hm he
  have ha : 0 ≤ a := by
    unfold a
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < p)).mpr (by linarith))
  let B := Real.sqrt (2*D*p^(7/8:ℝ)*E^a)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B^2 = 2*D*p^(7/8:ℝ)*E^a := Real.sq_sqrt (by positivity)
  have hwp : ∀ t > 0, t ≤ 1 → ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∀ x, ‖x‖ = Real.sqrt n → |g x| ≤ 2) →
      (∫ x, P t g x^2 ∂ν) ≤ D * p^(7/8:ℝ)/Real.sqrt t * (∫ x, g x^2 ∂round n)^a :=
    hShort n hn ρ A hPair ν hν hGen hMass p hp
  have hStep (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      ‖u t - u (2*t)‖ ≤ B*t^(1/12:ℝ) := by
    let g := fun x => f x - P t f x
    have hg : ContDiff ℝ ∞ g := hf.sub ((hK.2.2.2 f hf).2.1 t ht)
    have hg₂ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |g x| ≤ 2 := by
      calc
        _ ≤ |f x|+|P t f x| := abs_sub _ _
        _ ≤ 1+1 := add_le_add (hf₁ x hx)
          (round_heatKernel_apply_abs_le hK hf.continuous 1 hf₁ ht.le hx)
        _ = _ := by norm_num
    have h2t : 0 ≤ 2*t := by positivity
    have hL : ‖u t - u (2*t)‖^2 = ∫ x, P t g x^2 ∂ν := by
      rw [real_Lp_normSq]
      apply integral_congr_ae
      filter_upwards [finiteHeatLp_ae hν hK hf ht.le, finiteHeatLp_ae hν hK hf h2t,
        Lp.coeFn_sub (u t) (u (2*t)), hν] with x hx hy hs hxs
      change u t x = _ at hx
      change u (2*t) x = _ at hy
      rw [hs, Pi.sub_apply, hx, hy, ← heat_trace_compose hn₀ hK (joint_laplacian hn₀) hf ht hxs]
    have hUV : (∫ x, g x^2 ∂round n) ≤ 2*t*E :=
      (round_heat_dirichlet_step hn₀ hK (joint_laplacian hn₀) hf ht).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) (by positivity))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hL,mul_pow,hBsq,← Real.rpow_mul_natCast ht.le,
      show (1/12:ℝ)*(2:ℕ) = 1/6 by norm_num]
    exact (hwp t ht ht₁ g hg hg₂).trans
      (trace_power_budget hD hp ht ht₁ (integral_nonneg fun _ => sq_nonneg _) hE hUV)
  have hSub : ‖u 0-u 1‖ ≤ B/(1-q) :=
    dyadic_heat_trace_geometric hB (finiteHeatLp_continuous_at_zero hν hK hf) hStep
  have hOne : ‖u 1‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    rw [hBsq,real_Lp_normSq]
    have hEq : (∫ x, (u 1 x)^2 ∂ν) = ∫ x, (P 1 f x)^2 ∂ν :=
      integral_congr_ae ((finiteHeatLp_ae hν hK hf zero_le_one).mono fun x hx => by
        change u 1 x ^ 2 = P 1 f x ^ 2
        exact congrArg (fun a : ℝ => a^2) hx)
    rw [hEq]
    have h := hwp 1 zero_lt_one le_rfl f hf (fun x hx => (hf₁ x hx).trans (by norm_num))
    rw [Real.sqrt_one,div_one] at h
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm
      (le_add_of_nonneg_right he : m ≤ E) ha) (show 0 ≤ D*p^(7/8:ℝ) by positivity)
    exact hh.trans (by
      have hN : 0 ≤ D*p^(7/8:ℝ)*E^a := by positivity
      nlinarith only [hN])
  have hnorm : ‖u 0‖ ≤ B*Q := by
    calc
      ‖u 0‖ ≤ ‖u 0-u 1‖+‖u 1‖ := norm_le_norm_sub_add _ _
      _ ≤ B/(1-q)+B := add_le_add hSub hOne
      _ = B*Q := by unfold Q; rw [div_eq_mul_inv]; ring
  have hL : ‖u 0‖^2 = ∫ x, f x^2 ∂ν := by
    rw [real_Lp_normSq]
    exact integral_congr_ae ((finiteHeatLp_ae hν hK hf le_rfl).mono fun x hx => by
      have hx₀ : u 0 x = f x := by simpa [u,heatApply] using hx
      exact congrArg (fun a : ℝ => a^2) hx₀)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hL,mul_pow,hBsq] at hSq
  exact hSq.trans_eq (by ring)

end YauGap.Selection
