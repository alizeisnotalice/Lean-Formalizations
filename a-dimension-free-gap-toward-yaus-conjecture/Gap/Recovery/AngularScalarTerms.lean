module

public import Gap.Recovery.VectorHeatEnergy
public import Gap.Angular.Lemma63
public import Gap.Geometry.HeatTraceCommutation

/-! # Scalar quadratic terms in the angular energy identity -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

variable {n : ℕ}

/-- The actual round heat quadratic expression dominates the constant
mode for every smooth signed input. -/
theorem round_heat_pair_ge_mean_sq (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : 0 < t) :
    (∫ x,f x ∂round n)^2 ≤ ∫ x, f x*heatApply (kernel n) t f x ∂round n := by
  let b := t/2
  have hb : 0 < b := half_pos ht
  let P := fun r => heatApply (kernel n) r
  let g := P b f
  have hg : ContDiff ℝ ∞ g := (heat_solves hn hf).2.1 b hb
  have hP : P t f =ᵐ[round n] P b g := by
    change heatApply (kernel n) t f =ᵐ[round n] heatApply (kernel n) b (heatApply (kernel n) b f)
    rw [show t = b+b by dsimp [b]; ring]
    exact round_heatKernel_semigroup_smooth_ae hn (actual_heat_kernel hn) (joint_laplacian hn) hf hb hb.le
  have hA : (∫ x, f x*P t f x ∂round n) = ∫ x, g x^2 ∂round n := by
    have he : (fun x => f x*P t f x) =ᵐ[round n] fun x => f x*P b g x :=
      hP.mono fun x hx => congrArg (f x * ·) hx
    rw [integral_congr_ae he]
    change (∫ x,f x*heatApply (kernel n) b g x ∂round n) = _
    rw [← round_heat_pair_symm (actual_heat_kernel hn) hf hg hb]
    apply integral_congr_ae
    exact ae_of_all _ fun x => (sq (g x)).symm
  have hm : (∫ x,g x ∂round n) = ∫ x,f x ∂round n := by
    rw [← scalarRotationHeat_mean hn (Real.toNNReal b) hf.continuous]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx using (scalarRotationHeat_eq_heatApply hn hb hf.continuous hx).symm
  have hVol := isotropic_round_stress hn
  have hJ := weighted_square_jensen (μ := round n) (k := fun _ => 1) (f := g)
    (integrable_const 1) (ae_of_all _ fun _ => zero_le_one)
    (by simp [measureReal_def])
    (by simpa only [one_mul] using hVol.integrable hg.continuous)
    (by
      have hi : Integrable (fun y => g y ^ 2) (round n) := hVol.integrable (hg.continuous.pow 2)
      simpa only [one_mul] using hi)
  simpa only [one_mul,hm,← hA] using hJ

private theorem scalarRotationHeat_joint (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f) :
    Continuous (fun p : ℝ × Amb n => scalarRotationHeat hn (Real.toNNReal p.1) f p.2) := by
  let g := fun p : Amb n × TensorRotationGroup n => f ((p.2 : End n) p.1)
  have hco : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hg : Continuous g := hf.comp ((hco.comp continuous_snd).clm_apply continuous_fst)
  exact rotation_integral_joint_continuous hn hg

private theorem round_heat_primitive_eq_rotation_integral (hn : 0 < n)
    {f : Amb n → ℝ} (hf : Continuous f) {l : ℝ} (hl : 0 ≤ l)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l f x = ∫ r in 0..l, scalarRotationHeat hn (Real.toNNReal r) f x := by
  unfold Endpoint.roundHeatPrimitive
  simp only [intervalIntegral.integral_of_le hl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (scalarRotationHeat_eq_heatApply hn hr.1 hf hx).symm

private theorem round_heat_primitive_mixed_fubini (hn : 0 < n)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g) {l : ℝ} (hl : 0 ≤ l) :
    (∫ x, g x*Endpoint.roundHeatPrimitive n l f x ∂round n) =
      ∫ r in 0..l,∫ x,g x*scalarRotationHeat hn (Real.toNNReal r) f x ∂round n := by
  let F := fun p : Amb n × ℝ => g p.1*scalarRotationHeat hn (Real.toNNReal p.2) f p.1
  have hF : Continuous F := (hg.comp continuous_fst).mul ((scalarRotationHeat_joint hn hf).comp continuous_swap)
  rw [intervalIntegral.integral_of_le hl,← integral_integral_swap (joint_integrable_round_time hF)]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [round_heat_primitive_eq_rotation_integral hn hf hl hx,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hl]

/-- The centered quadratic form of the actual heat primitive is positive.
In particular the precise constant-mode subtraction in (A:12) has the
correct sign for arbitrary signed charges. -/
theorem round_heat_primitive_centered_pair_nonneg (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ (∫ x, f x*Endpoint.roundHeatPrimitive n l f x ∂round n) - l*(∫ x,f x ∂round n)^2 := by
  let m := (∫ x,f x ∂round n)^2
  rw [round_heat_primitive_mixed_fubini hn hf.continuous hf.continuous hl]
  have hI : IntervalIntegrable (fun r => ∫ x,f x*scalarRotationHeat hn (Real.toNNReal r) f x ∂round n)
      volume 0 l := by
    let g := fun (r : ℝ) (x : Amb n) => f x*scalarRotationHeat hn (Real.toNNReal r) f x
    have hC : Continuous (Function.uncurry g) :=
      (hf.continuous.comp continuous_snd).mul (scalarRotationHeat_joint hn hf.continuous)
    exact ((Smoothing.round_param n).continuous_integral hC).intervalIntegrable 0 l
  have hm : (∫ r in 0..l, (fun _ : ℝ => m) r) = l*m := by simp
  apply sub_nonneg.mpr
  change l*m ≤ _
  rw [← hm]
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl]
  apply integral_mono_ae (integrable_const m) hI.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hp := round_heat_pair_ge_mean_sq hn hf hr.1
  refine hp.trans_eq ?_
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [scalarRotationHeat_eq_heatApply hn hr.1 hf.continuous hx]

/-- The two centered scalar terms in (A:12) obey the single-time positive
majorant estimate with numerical constant one. -/
theorem round_angular_scalar_terms_le (hn : 0 < n)
    {ρ V G : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hG : ContDiff ℝ ∞ G)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {C l B : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (hB : 0 ≤ B)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B) :
    |(∫ x,G x*Endpoint.roundHeatPrimitive n l (fun y => ρ y*G y) x ∂weighted ρ) -
      l*(∫ x,G x ∂weighted ρ)^2| ≤ C^2*B*(∫ x,V x ∂weighted ρ) := by
  let f := fun x => ρ x*G x
  let W := fun x => ρ x*V x
  let J := fun k => Endpoint.roundHeatPrimitive n l k
  have hf : ContDiff ℝ ∞ f := h.1.mul hG
  have hW : Continuous W := h.1.continuous.mul hV
  have hF : ∀ᵐ x ∂round n, J W x ≤ B := hFirst
  have hBds : ∀ᵐ x ∂round n, |J f x| ≤ C*B := by
    have h₁ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : f y ≤ (C • W) y := by
      have hp := (h.2.2.2 y hy).1.le
      have hh := mul_le_mul_of_nonneg_left ((le_abs_self (G y)).trans (hDom y hy)) hp
      simpa only [f,W,Pi.smul_apply,smul_eq_mul,mul_left_comm] using hh
    have h₂ (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : ((-C) • W) y ≤ f y := by
      have hp := (h.2.2.2 y hy).1.le
      have hlower : -(C*V y) ≤ G y := (abs_le.mp (hDom y hy)).1
      have hh := mul_le_mul_of_nonneg_left hlower hp
      simpa only [f,W,Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg,mul_left_comm] using hh
    filter_upwards [round_support n,hF] with x hx hFx
    have hTop := Endpoint.round_heat_primitive_mono hn hl.le hf.continuous (hW.const_smul C) h₁ hx
    have hLow := Endpoint.round_heat_primitive_mono hn hl.le (hW.const_smul (-C)) hf.continuous h₂ hx
    change J f x ≤ J (C • W) x at hTop
    change J ((-C) • W) x ≤ J f x at hLow
    have hE (a : ℝ) : J (a • W) x = a*J W x := Endpoint.round_heat_primitive_smul W x a
    rw [hE] at hTop hLow
    have hT := mul_le_mul_of_nonneg_left hFx hC
    exact abs_le.mpr ⟨by linarith only [hT,hLow],hTop.trans hT⟩
  have hNonneg : 0 ≤ (∫ x,f x*J f x ∂round n) - l*(∫ x,f x ∂round n)^2 :=
    round_heat_primitive_centered_pair_nonneg hn hf hl.le
  have he : (∫ x,G x*J f x ∂weighted ρ) = ∫ x,f x*J f x ∂round n := by
    rw [weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all _ fun x => (mul_assoc _ _ _).symm
  have hm : (∫ x,G x ∂weighted ρ) = ∫ x,f x ∂round n := weighted_integral_eq_mul h G
  have hVM : (∫ x,V x ∂weighted ρ) = ∫ x,W x ∂round n := weighted_integral_eq_mul h V
  change |(∫ x,G x*J f x ∂weighted ρ) - l*(∫ x,G x ∂weighted ρ)^2| ≤ _
  rw [he,hm,abs_of_nonneg hNonneg,hVM]
  have hJExists : ∃ U : Amb n → ℝ, Continuous U ∧ ∀ᵐ x ∂round n, J f x = U x := by
    obtain ⟨u,hu,hmean,hLap,huJ⟩ := lemma63_angular_energy hn h hG
    obtain ⟨heq,hIdentity⟩ := huJ l hl
    let q := fun x => u x - scalarRotationHeat hn (Real.toNNReal l) u x + l*(∫ x,G x ∂weighted ρ)
    have hP : Continuous (scalarRotationHeat hn (Real.toNNReal l) u) :=
      (scalarRotationHeat_joint hn hu.continuous).comp (continuous_const.prodMk continuous_id)
    exact ⟨q,(hu.continuous.sub hP).add continuous_const,
      (round_support n).mono fun x hx => (heq x hx).symm⟩
  obtain ⟨U,hU,hUae⟩ := hJExists
  have hInt : Integrable (fun x => f x*J f x) (round n) :=
    ((isotropic_round_stress hn).integrable (hf.continuous.mul hU)).congr
      (hUae.mono fun x hx => by
        change f x*U x = f x*J f x
        rw [hx])
  have hUpper : (∫ x,f x*J f x ∂round n) ≤ C^2*B*(∫ x,W x ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hInt ((isotropic_round_stress hn).integrable (hW.const_mul (C^2*B)))
    filter_upwards [hBds,round_support n] with x hJ hx
    have hfAbs : |f x| ≤ C*W x := by
      have hρ := (h.2.2.2 x hx).1.le
      change |ρ x*G x| ≤ _
      rw [abs_mul,abs_of_nonneg hρ]
      simpa only [W,mul_left_comm] using mul_le_mul_of_nonneg_left (hDom x hx) hρ
    have hpos : 0 ≤ C*W x := mul_nonneg hC (mul_nonneg ((h.2.2.2 x hx).1.le) (hVpos x hx))
    calc
      _ ≤ |f x*J f x| := le_abs_self _
      _ = |f x| * |J f x| := abs_mul _ _
      _ ≤ (C*W x)*(C*B) := mul_le_mul hfAbs hJ (abs_nonneg _) hpos
      _ = _ := by ring
  linarith only [hUpper,mul_nonneg hl.le (sq_nonneg (∫ x,f x ∂round n))]

end YauGap.Recovery
