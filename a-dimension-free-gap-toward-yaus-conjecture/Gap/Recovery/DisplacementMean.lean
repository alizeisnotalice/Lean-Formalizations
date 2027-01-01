module

public import Gap.Recovery.SupportedHeatTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- The mean term in (M.31) with arbitrary short-time density exponent
strictly less than one. The series is taken in the true L² norm of the
possibly singular starting measure. -/
theorem round_heat_displacement_mean (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n r y x ∂μ) ≤ D * r ^ (-β)) :
    let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
    let a := (1-β)/2
    (∫ y, (f y - heatApply (kernel n) t f y) ^ 2 ∂μ) ≤
      (Real.sqrt (2*D*E) * t^a / (1 - (2 : ℝ)^(-a))) ^ 2 := by
  let K := kernel n
  let U := supportedHeatLp hn hμ hf
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let a := (1-β)/2
  let q := (2 : ℝ)^(-a)
  let A := Real.sqrt (2*D*E)
  have ha : 0 < a := by dsimp [a]; linarith only [hβ]
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hK := actual_heat_kernel hn
  have hStep (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) :
      ‖U r - U (2*r)‖ ≤ A * r^a := by
    let F := fun x => f x - heatApply K r f x
    have hF : ContDiff ℝ ∞ F := hf.sub ((heat_solves hn hf).2.1 r hr)
    have hLs : (∫ y, (U r - U (2*r)) y ^ 2 ∂μ) = ∫ y, heatApply K r F y ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [supportedHeatLp_ae hn hμ hf hr.le,
        supportedHeatLp_ae hn hμ hf (show 0 ≤ 2*r by positivity),
        Lp.coeFn_sub (U r) (U (2*r)), hμ] with y hy₁ hy₂ hsub hy
      change U r y = _ at hy₁
      change U (2*r) y = _ at hy₂
      rw [hsub, Pi.sub_apply, hy₁, hy₂, heat_trace_compose hn hK (joint_laplacian hn) hf hr hy]
    have hJ (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
        heatApply K r F y ^ 2 ≤ heatApply K r (fun x => F x ^ 2) y := by
      have hKy := (kernel_slice hn hr y).continuous
      simp only [heatApply, ite_eq_right hr.ne']
      exact weighted_square_jensen (round_integrable_of_continuous hKy)
        ((round_support n).mono fun x hx => (kernel_positive hn hr hy hx).le)
        (hK.2.2.1 r hr y hy) (round_integrable_of_continuous (hKy.mul hF.continuous))
        (round_integrable_of_continuous (hKy.mul (hF.continuous.pow 2)))
    have hI := integral_mono_ae
      ((memLp_roundSupport hμ (((heat_solves hn hF).2.1 r hr).continuous.pow 2)).integrable (by norm_num))
      ((memLp_roundSupport hμ ((heat_solves hn (hF.pow 2)).2.1 r hr).continuous).integrable (by norm_num))
      (hμ.mono hJ)
    have hK₂ := integral_heat_on_supported_le hn hμ (hF.continuous.pow 2)
      (fun x _ => sq_nonneg (F x)) hr (hDensity r hr hrT)
    have hde := round_heat_dirichlet_step hn hK (joint_laplacian hn) hf hr
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [real_Lp_normSq,hLs]
    calc
      _ ≤ (D*r^(-β))*(2*r*E) := hI.trans (hK₂.trans
        (mul_le_mul_of_nonneg_left hde (by positivity)))
      _ = (A*r^a)^2 := by
        have hPower : r^(-β)*r = r^(1-β) := by
          calc
            _ = r^(-β) * r^(1 : ℝ) := by rw [Real.rpow_one]
            _ = r^(1-β) := by rw [← Real.rpow_add hr]; congr 1; ring
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2*D*E by positivity),
          ← Real.rpow_mul_natCast hr.le]
        rw [show a*(2 : ℕ) = 1-β by simp [a]]
        calc
          _ = 2*D*E*(r^(-β)*r) := by ring
          _ = _ := by rw [hPower]
  have h0 : Tendsto (fun m : ℕ => t / (2 : ℝ)^m) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      Eventually.of_forall fun _ => mem_Ici.mpr (by positivity)⟩
  have hCt : Tendsto U (𝓝[Ici (0 : ℝ)] 0) (𝓝 (U 0)) :=
    supportedHeatLp_continuous_at_zero hn hμ hf
  have hLimit := hCt.comp h0
  have hs (m : ℕ) : ‖U (t / (2 : ℝ)^(m+1)) - U (t / (2 : ℝ)^m)‖ ≤ (A*t^a)*q^m := by
    let r := t / (2 : ℝ)^(m+1)
    have hr : 0 < r := by positivity
    have hrT : r ≤ T := (div_le_self ht.le (one_le_pow₀ (by norm_num))).trans htT
    have h := hStep r hr hrT
    have he : 2*r = t / (2 : ℝ)^m := by dsimp [r]; rw [pow_succ]; ring
    rw [he] at h
    have hpow : r^a = t^a * q^(m+1) := by
      dsimp only [r, q]
      rw [Real.div_rpow ht.le (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (show 0 ≤ (2 : ℝ)^(m+1) by positivity),
        ← Real.rpow_natCast_mul (show 0 ≤ (2 : ℝ) by norm_num),
        ← Real.rpow_mul_natCast (show 0 ≤ (2 : ℝ) by norm_num)]
      congr 2
      ring
    change ‖U r - U (t / (2 : ℝ)^m)‖ ≤ _
    rw [hpow, pow_succ] at h
    exact h.trans (by
      have he : A * (t^a * (q^m*q)) = (A*t^a*q^m)*q := by ring
      rw [he]
      exact mul_le_of_le_one_right (by positivity) hq₁.le)
  have hMain := norm_sub_limit_of_geometric_steps hLimit (show 0 ≤ A*t^a by positivity) hq hq₁ hs
  have ht₀ : t / (2 : ℝ)^(0 : ℕ) = t := by rw [pow_zero, div_one]
  change ‖U 0 - U (t / (2 : ℝ)^(0 : ℕ))‖ ≤ _ at hMain
  rw [ht₀] at hMain
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hMain 2
  rw [real_Lp_normSq] at hSq
  change (∫ y, (f y - heatApply K t f y)^2 ∂μ) ≤ ((A*t^a)/(1-q))^2
  refine le_trans (le_of_eq ?_) hSq
  apply integral_congr_ae
  filter_upwards [supportedHeatLp_ae hn hμ hf (t := 0) le_rfl,
    supportedHeatLp_ae hn hμ hf ht.le, Lp.coeFn_sub (U 0) (U t)] with y hy₀ hy hsub
  change U 0 y = _ at hy₀
  change U t y = _ at hy
  rw [hsub, Pi.sub_apply, hy₀, hy]
  rw [show heatApply (kernel n) 0 f y = f y by simp [heatApply]]

end YauGap.Recovery
