module

public import Gap.Recovery.PerturbationPicardConvergence
public import Gap.Recovery.PerturbationEnergyCross
public import Gap.Core.Smoothing.Cone

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- Relative to a fixed input's density bound, its actual stress energy
is controlled by the volume gradient norms. -/
theorem smooth_stress_energy_abs_le_volume {ρ f g : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ x, ‖x‖ = Real.sqrt n → ρ x ≤ M) :
    |mixedEnergy (weighted ρ) A f g| ≤
      M*Real.sqrt (∫ x,‖gradS f x‖^2 ∂round n)*Real.sqrt (∫ x,‖gradS g x‖^2 ∂round n) := by
  rw [mixedEnergy_eq_integral_tangent_gradients h f g,weighted_integral_eq_mul h]
  let F := fun x => ρ x*⟪A x (gradS f x),gradS g x⟫_ℝ
  let a := fun x => ‖gradS f x‖
  let b := fun x => ‖gradS g x‖
  have ha : Continuous a := (contDiff_gradS hf).continuous.norm
  have hb : Continuous b := (contDiff_gradS hg).continuous.norm
  have hF : Continuous F := h.1.continuous.mul
    ((h.2.1.continuous.clm_apply (contDiff_gradS hf).continuous).inner (contDiff_gradS hg).continuous)
  have hLe : ∀ᵐ x ∂round n, |F x| ≤ M*(a x*b x) := (round_support n).mono fun x hx => by
    have hA := (h.2.2.2 x hx).2.1
    have hρ := (h.2.2.2 x hx).1.le
    have hC : ‖A x (gradS f x)‖ ≤ a x := (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (Smoothing.admissible_norm_le hA) (norm_nonneg _)).trans_eq (one_mul _))
    change |ρ x*⟪A x (gradS f x),gradS g x⟫_ℝ| ≤ _
    rw [abs_mul,abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) hρ).trans
      (mul_le_mul_of_nonneg_right (hR x hx) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hI := integral_mono_ae ((Smoothing.round_param n).integrable hF.abs)
    (((Smoothing.round_param n).integrable (ha.mul hb)).const_mul M) hLe
  rw [integral_const_mul] at hI
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt (memLp_roundSupport (round_support n) ha)
    (memLp_roundSupport (round_support n) hb)
  change (∫ x, |‖gradS f x‖| * |‖gradS g x‖| ∂round n) ≤ _ at hCS
  simp only [abs_norm] at hCS
  exact (abs_integral_le_integral_abs (μ := round n) (f := F)).trans
    (hI.trans ((mul_le_mul_of_nonneg_left hCS hM).trans_eq (by ring)))

/-- At a fixed input every charge in the smooth Picard chain has finite
uniform volume gradient energy, while successive potentials converge in
volume gradient energy. The corresponding stress-energy cross error
therefore tends to zero before any change of input or of parameters. -/
theorem smooth_perturbation_picard_cross_residual (hn : 0 < n)
    {ρ V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) {s l q κ : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hκq : κ*q ≤ 1/2)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hPot : ∀ x, ‖x‖ = Real.sqrt n → Endpoint.roundHeatPrimitive n l (ρ*V) x ≤ s*q)
    (U : ℕ → Amb n → ℝ) (hU₀ : U 0 = 0) (hU : ∀ i, ContDiff ℝ ∞ (U i))
    (hBound : ∀ i x, ‖x‖ = Real.sqrt n → 0 ≤ U i x ∧ U i x ≤ 2*q)
    (hRep : ∀ i x, ‖x‖ = Real.sqrt n → U (i+1) x = s⁻¹*Endpoint.roundHeatPrimitive n l
      (fun y => (ρ y*V y)*(1+κ*U i y)) x)
    (hLap : ∀ i x, ‖x‖ = Real.sqrt n → -s*lapS (U (i+1)) x =
      (ρ x*V x)*(1+κ*U i x) - heatApply (kernel n) l (fun y => (ρ y*V y)*(1+κ*U i y)) x) :
    Tendsto (fun i => mixedEnergy (weighted ρ) A (fun x => (1+κ*U i x)*V x) (U (i+1)-U i)) atTop (𝓝 0) := by
  let J := fun i x => (1+κ*U i x)*V x
  let H := fun i => U (i+1)-U i
  let F := fun i x => (ρ x*V x)*(1+κ*U i x)
  have hJ (i : ℕ) : ContDiff ℝ ∞ (J i) := (contDiff_const.add (contDiff_const.mul (hU i))).mul hV
  have hH (i : ℕ) : ContDiff ℝ ∞ (H i) := (hU (i+1)).sub (hU i)
  have hF (i : ℕ) : ContDiff ℝ ∞ (F i) := (h.1.mul hV).mul (contDiff_const.add (contDiff_const.mul (hU i)))
  have hρPos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ ρ x := (h.2.2.2 x hx).1.le
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    ((h.1.continuous.mul hV.continuous).continuousOn)
  obtain ⟨Vmax,hVmax⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hV.continuous.continuousOn
  obtain ⟨R,hR⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn h.1.continuous.continuousOn
  have hAt (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : (0 ≤ ρ x*V x ∧ ρ x*V x ≤ M) ∧
      (0 ≤ V x ∧ V x ≤ Vmax) ∧ ρ x ≤ R := by
    have hS := mem_sphere_zero_iff_norm.mpr hx
    have h1 := hM x hS
    have h2 := hVmax x hS
    have h3 := hR x hS
    exact ⟨⟨mul_nonneg (hρPos x hx) (hVpos x hx), (le_abs_self _).trans h1⟩,
      ⟨hVpos x hx,(le_abs_self _).trans h2⟩,(le_abs_self _).trans h3⟩
  let L := 2*max M 0
  let V₀ := max Vmax 0
  let R₀ := max R 0
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (le_max_right _ _)
  have hA (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ 1+κ*U i x ∧ 1+κ*U i x ≤ 2 := by
    have h1 := (hBound i x hx).1
    have h2 := mul_le_mul_of_nonneg_left (hBound i x hx).2 hκ
    exact ⟨by positivity,by nlinarith only [h2,hκq]⟩
  have hFL (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ F i x ∧ F i x ≤ L := by
    have he : F i x = (ρ x*V x)*(1+κ*U i x) := rfl
    rw [he]
    obtain ⟨h1,h2⟩ := (hAt x hx).1
    obtain ⟨ha,hb⟩ := hA i x hx
    exact ⟨mul_nonneg h1 ha,(mul_le_mul (h2.trans (le_max_left _ _)) hb ha (le_max_right _ _)).trans_eq (mul_comm _ _)⟩
  have hLapL (i : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |s*lapS (U i) x| ≤ L := by
    cases i with
    | zero =>
      rw [hU₀]
      change |s*lapS (fun _ : Amb n => 0) x| ≤ L
      rw [round_lapS_const,Pi.zero_apply,mul_zero,abs_zero]
      exact hL
    | succ i =>
      have h₁ := round_heat_apply_mono hn hl.le continuous_const (hF i).continuous (fun y hy => (hFL i y hy).1) hx
      have h₂ := round_heat_apply_mono hn hl.le (hF i).continuous continuous_const (fun y hy => (hFL i y hy).2) hx
      rw [round_heat_apply_const hn hl.le hx] at h₁ h₂
      have he := hLap i x hx
      change -s*lapS (U (i+1)) x = F i x - heatApply (kernel n) l (F i) x at he
      obtain ⟨hF₀,hF₁⟩ := hFL i x hx
      exact abs_le.mpr ⟨by linarith only [he,h₁,h₂,hF₀,hF₁],by linarith only [he,h₁,h₂,hF₀,hF₁]⟩
  have hGradU (i : ℕ) : (∫ x,‖gradS (U i) x‖^2 ∂round n) ≤ (2*q*L)/s := by
    apply (le_div_iff₀ hs).2
    rw [mul_comm]
    exact round_gradient_sq_of_bounded_laplacian hn (hU i) hs (by positivity) hL (fun x hx => by
      rw [abs_of_nonneg (hBound i x hx).1]; exact (hBound i x hx).2) (hLapL i)
  have hDiff := smooth_perturbation_picard_difference hn h.1.continuous hV.continuous hs hl hκ hq
    hρPos hVpos hPot U hU₀ (fun i => (hU i).continuous) hBound hRep
  have hGradH (i : ℕ) : (∫ x,‖gradS (H i) x‖^2 ∂round n) ≤ (2*q*(κ*q)^i)*(2*L)/s := by
    apply (le_div_iff₀ hs).2
    rw [mul_comm]
    refine round_gradient_sq_of_bounded_laplacian hn (hH i) hs (by positivity) (by positivity) (hDiff i) ?_
    intro x hx
    change |s*lapS (U (i+1)-U i) x| ≤ _
    rw [lapS_sub_smooth (hU (i+1)) (hU i),Pi.sub_apply,mul_sub]
    exact (abs_sub _ _).trans (by linarith only [hLapL (i+1) x hx,hLapL i x hx])
  let B := 8*(∫ x,‖gradS V x‖^2 ∂round n) + 2*κ^2*V₀^2*((2*q*L)/s)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hGradJ (i : ℕ) : (∫ x,‖gradS (J i) x‖^2 ∂round n) ≤ B := by
    let a := fun x => 1+κ*U i x
    have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul (hU i))
    have hI₁ : Integrable (fun x => ‖gradS V x‖^2) (round n) :=
      (Smoothing.round_param n).integrable ((contDiff_gradS hV).continuous.norm.pow 2)
    have hI₂ : Integrable (fun x => ‖gradS (U i) x‖^2) (round n) :=
      (Smoothing.round_param n).integrable ((contDiff_gradS (hU i)).continuous.norm.pow 2)
    have hs₀ : (∫ x,‖gradS (J i) x‖^2 ∂round n) ≤
        ∫ x,8*‖gradS V x‖^2+(2*κ^2*V₀^2)*‖gradS (U i) x‖^2 ∂round n := by
      refine integral_mono_ae ((Smoothing.round_param n).integrable ((contDiff_gradS (hJ i)).continuous.norm.pow 2))
        ((hI₁.const_mul 8).add (hI₂.const_mul (2*κ^2*V₀^2))) ?_
      filter_upwards [round_support n] with x hx
      have hGrad : gradS a x = κ • gradS (U i) x := by
        let b : Amb n → ℝ := fun _ => 1
        have hb : ContDiff ℝ ∞ b := contDiff_const
        have hκU : ContDiff ℝ ∞ (κ • U i) := (hU i).const_smul κ
        change gradS (b+κ • U i) x = _
        rw [Moving.gradS_add hb hκU,Pi.add_apply,Geometry.gradS_const_smul κ (U i) x]
        simp [b,gradS,gradient]
      let d := V x • (κ • gradS (U i) x)
      let w := a x • gradS V x
      change ‖gradS (a*V) x‖^2 ≤ _
      rw [gradS_product_apply ha hV x,hGrad]
      change ‖d+w‖^2 ≤ _
      have hd₁ : ‖d‖ ≤ V₀*κ*‖gradS (U i) x‖ := by
        unfold d
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (hVpos x hx),Real.norm_of_nonneg hκ]
        have h := mul_le_mul_of_nonneg_right ((hAt x hx).2.1.2.trans (le_max_left Vmax (0:ℝ)))
          (show 0 ≤ κ*‖gradS (U i) x‖ by positivity)
        exact h.trans_eq (by ring)
      have hw₁ : ‖w‖ ≤ 2*‖gradS V x‖ := by
        unfold w
        rw [norm_smul,Real.norm_of_nonneg (hA i x hx).1]
        exact mul_le_mul_of_nonneg_right (hA i x hx).2 (norm_nonneg _)
      have hd₂ := pow_le_pow_left₀ (norm_nonneg _) hd₁ 2
      have hw₂ := pow_le_pow_left₀ (norm_nonneg _) hw₁ 2
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d w) 2
      nlinarith only [hd₂,hw₂,hh,sq_nonneg (‖d‖-‖w‖)]
    rw [integral_add (hI₁.const_mul 8) (hI₂.const_mul (2*κ^2*V₀^2)),integral_const_mul,integral_const_mul] at hs₀
    exact hs₀.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hGradU i) (by positivity)) _)
  let p := fun i : ℕ => ((2*q*(κ*q)^i)*(2*L))/s
  have hp : Tendsto p atTop (𝓝 0) := by
    have hp₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hκ hq) (hκq.trans_lt (by norm_num))
    have hp₁ := (((hp₀.const_mul (2*q)).mul_const (2*L)).div_const s)
    simpa only [p,mul_zero,zero_mul,zero_div] using hp₁
  have hp' : Tendsto (fun i => R₀*Real.sqrt B*Real.sqrt (p i)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hp).const_mul (R₀*Real.sqrt B)
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using h
  have hNeg : Tendsto (fun i => -(R₀*Real.sqrt B*Real.sqrt (p i))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hp'.neg
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hPoint (i : ℕ) : |mixedEnergy (weighted ρ) A (J i) (H i)| ≤ R₀*Real.sqrt B*Real.sqrt (p i) := by
    refine (smooth_stress_energy_abs_le_volume h (hJ i) (hH i) hR₀
      (fun x hx => (hAt x hx).2.2.trans (le_max_left R 0))).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hGradJ i)) hR₀
    have h2 := Real.sqrt_le_sqrt (hGradH i)
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg hR₀ (Real.sqrt_nonneg _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hNeg hp'
    (Eventually.of_forall fun i => (abs_le.mp (hPoint i)).1)
    (Eventually.of_forall fun i => (abs_le.mp (hPoint i)).2)

end YauGap.Recovery
