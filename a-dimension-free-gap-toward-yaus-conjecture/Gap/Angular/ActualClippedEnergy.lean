module

public import Gap.Angular.ClippingQuadratic
public import Gap.Endpoint.SelectedResponseBudgets
public import Gap.Geometry.HalfBound

open MeasureTheory Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection

variable {n : ℕ}

theorem gradS_pair_eq_ambient {A : Amb n → End n} {f g : Amb n → ℝ} {x : Amb n}
    (hA : Admissible x (A x)) : ⟪A x (gradS f x),gradS g x⟫ =
      ⟪A x (gradient f x),gradient g x⟫ := by
  have h1 := DFunLike.congr_fun (comp_proj_of_annihilates hA.1) (gradient f x)
  have h2 := DFunLike.congr_fun (proj_comp_of_admissible hA) (gradient f x)
  unfold gradS
  rw [show A x (proj x (gradient f x)) = A x (gradient f x) from h1]
  rw [← proj_inner_swap,show proj x (A x (gradient f x)) = A x (gradient f x) from h2]

noncomputable def roundGradSq (n : ℕ) (f : Amb n → ℝ) : ℝ :=
  ∫ x, ‖gradS f x‖^2 ∂round n

noncomputable def clipRegionBudget (n : ℕ) (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (a h : Amb n → ℝ) : ℝ :=
  (∫ x in {x | |a x| ≤ h x}, ⟪A x (gradient a x),gradient a x⟫ ∂weighted ρ)
    + s * ∫ x in {x | |a x| ≤ h x}, ‖gradS a x‖^2 ∂round n

noncomputable def smoothFormNorm (n : ℕ) (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (h : Amb n → ℝ) : ℝ :=
  Real.sqrt (massSq (weighted ρ) h + energy (weighted ρ) A h + s * roundGradSq n h)

theorem smoothFormNorm_bounds {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s) (v : Amb n → ℝ) :
    Real.sqrt (massSq (weighted ρ) v) ≤ smoothFormNorm n ρ A s v ∧
    Real.sqrt (energy (weighted ρ) A v) ≤ smoothFormNorm n ρ A s v ∧
    Real.sqrt (s * roundGradSq n v) ≤ smoothFormNorm n ρ A s v := by
  have hm : 0 ≤ massSq (weighted ρ) v := integral_nonneg (fun _ ↦ sq_nonneg _)
  have he := h.2.2.1.energy_nonneg v
  have hV : 0 ≤ s * roundGradSq n v := mul_nonneg hs (integral_nonneg (fun _ ↦ sq_nonneg _))
  unfold smoothFormNorm
  exact ⟨Real.sqrt_le_sqrt (by linarith),Real.sqrt_le_sqrt (by linarith),Real.sqrt_le_sqrt (by linarith)⟩

theorem stress_integral_mul_abs_le {τ : Measure (Amb n)} {A : Amb n → End n}
    (h : IsStress τ A) {u v : Amb n → ℝ} (hu : Continuous u) (hv : Continuous v) :
    |∫ x, u x * v x ∂τ| ≤ Real.sqrt (massSq τ u) * Real.sqrt (massSq τ v) := by
  have hi : MemLp u 2 τ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 (h.integrable (hu.pow 2))
  have hj : MemLp v 2 τ := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2 (h.integrable (hv.pow 2))
  exact abs_integral_le_integral_abs.trans (by
    simpa only [abs_mul,massSq] using integral_abs_mul_le_sqrt_mul_sqrt hi hj)

theorem clip_mass_bound {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hP : SmoothPair ρ A) {ε : ℝ} (hε : 0 < ε) {a h : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ᵐ x ∂weighted ρ, 0 ≤ h x) :
    Real.sqrt (massSq (weighted ρ) (fun x ↦ monotoneClip ε (a x) (h x))) ≤
      2 * (Real.sqrt (massSq (weighted ρ) h) + ε) := by
  let τ := weighted ρ
  have hs : IsStress τ A := hP.2.2.1
  have := hs.1
  let c := fun x ↦ monotoneClip ε (a x) (h x)
  have hC := (monotoneClip_smooth ε ha hh).continuous
  have hMass0 (v : Amb n → ℝ) : 0 ≤ massSq τ v := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hi : massSq τ c ≤ 2 * (massSq τ h + ε^2) := by
    unfold massSq
    have hi' : Integrable (fun x ↦ h x^2 + ε^2) τ := hs.integrable ((hh.continuous.pow 2).add continuous_const)
    calc
      _ ≤ ∫ x, 2 * (h x^2 + ε^2) ∂τ := by
        apply integral_mono_ae (hs.integrable (hC.pow 2)) (hi'.const_mul 2)
        filter_upwards [hh0] with x hx
        have habs := monotoneClip_abs_le (a := a x) hε hx
        have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at h2
        exact h2.trans (by nlinarith [sq_nonneg (h x-ε)])
      _ = _ := by
        have hih : Integrable (fun x ↦ h x^2) τ := hs.integrable (hh.continuous.pow 2)
        have hie : Integrable (fun _ : Amb n ↦ ε^2) τ := integrable_const _
        rw [integral_const_mul, integral_add hih hie, integral_const]
        simp
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) hε.le))
  rw [Real.sq_sqrt (hMass0 c)]
  nlinarith only [hi,Real.sq_sqrt (hMass0 h), sq_nonneg (Real.sqrt (massSq τ h)),
    sq_nonneg ε, mul_nonneg (Real.sqrt_nonneg (massSq τ h)) hε.le]

theorem clip_energy_bound {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hP : SmoothPair ρ A) {ε : ℝ} (hε : 0 < ε) {a h : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ᵐ x ∂weighted ρ, 0 ≤ h x) :
    Real.sqrt (energy (weighted ρ) A (fun x ↦ monotoneClip ε (a x) (h x))) ≤
      2 * (Real.sqrt (energy (weighted ρ) A a) + Real.sqrt (energy (weighted ρ) A h)) := by
  let τ := weighted ρ
  have hs : IsStress τ A := hP.2.2.1
  let c := fun x ↦ monotoneClip ε (a x) (h x)
  have hE (v : Amb n → ℝ) : (∫ x, ⟪A x (gradS v x),gradS v x⟫ ∂τ) = energy τ A v :=
    integral_congr_ae (hs.2.2.2.1.mono (fun _ hx ↦ gradS_pair_eq_ambient hx))
  have htest := clip_global_energy hs hP.2.1.continuous (hs.2.2.2.1.mono (fun _ hx ↦ hx.2.2.1)) hε ha hh hh0
  change (∫ x, ⟪A x (gradS c x),gradS c x⟫ ∂τ) ≤ _ at htest
  simp only [hE] at htest
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [Real.sq_sqrt (hs.energy_nonneg c)]
  nlinarith only [htest,Real.sq_sqrt (hs.energy_nonneg a), Real.sq_sqrt (hs.energy_nonneg h),
    sq_nonneg (Real.sqrt (energy τ A a)), sq_nonneg (Real.sqrt (energy τ A h)),
    mul_nonneg (Real.sqrt_nonneg (energy τ A a)) (Real.sqrt_nonneg (energy τ A h))]

theorem clip_ambientLaplacian_test (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hp : SmoothPair ρ A) {s : ℝ} {a b c : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    s * (∫ x, ⟪gradS a x,gradS c x⟫ ∂round n) = ∫ x, b x * c x ∂weighted ρ := by
  rw [round_green hn ha hc,mul_neg, ← integral_const_mul, ← integral_neg, weighted_integral_eq_mul hp]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have h' := hX x hx
  unfold Xop at h'
  have hρ : ρ x ≠ 0 := (hp.2.2.2 x hx).1.ne'
  have hX' : ρ x * b x = -s * lapS a x := by
    rw [mul_comm, ← (div_eq_iff hρ).mp h', neg_mul]
  change - (s * (c x * lapS a x)) = ρ x * (b x * c x)
  conv_rhs => rw [← mul_assoc, hX']
  ring

theorem intrinsic_clipping_test_le (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hp : SmoothPair ρ A) {a c : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hCenter : (∫ x, a x ∂weighted ρ) = 0) :
    mixedEnergy (weighted ρ) A a c ≤
      (1/2) * Real.sqrt (massSq (weighted ρ) a) * Real.sqrt (massSq (weighted ρ) c) +
        Real.sqrt (defectFormValue (weighted ρ) A a) *
          Real.sqrt (energy (weighted ρ) A c) := by
  let τ := weighted ρ
  have hs := hp.2.2.1
  have hCS := Endpoint.smooth_half_defect_sq_le (by omega : 0 < n) hp ha hc
  have hD0 (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) : 0 ≤ defectFormValue τ A f := by
    have H := regularHalfBound n hn ρ A hp f hf
    unfold defectFormValue
    linarith only [H]
  have hDE : defectFormValue τ A c ≤ energy τ A c := by
    unfold defectFormValue
    exact sub_le_self _ (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hE : |mixedEnergy τ A a c - stressCovariance τ a c / 2| ≤
      Real.sqrt (defectFormValue τ A a) * Real.sqrt (energy τ A c) := by
    have hS := Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hD0 a ha)] at hS
    exact hS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDE) (Real.sqrt_nonneg _))
  have hCov : stressCovariance τ a c = ∫ x, a x * c x ∂τ := by
    unfold stressCovariance
    rw [hCenter]
    simp only [sub_zero,mul_sub]
    have hiac : Integrable (fun x ↦ a x*c x) τ := hs.integrable (ha.continuous.mul hc.continuous)
    rw [integral_sub hiac ((hs.integrable ha.continuous).mul_const _),integral_mul_const,
      hCenter,zero_mul,sub_zero]
  have hMass := le_abs_self (∫ x, a x * c x ∂τ) |>.trans (stress_integral_mul_abs_le hs ha.continuous hc.continuous)
  change mixedEnergy τ A a c ≤ _
  rw [hCov] at hE
  linarith only [(le_abs_self _).trans hE,hMass]

/-- Quantitative clipping on the actual selected scalar graph for any
smooth nonnegative threshold. The defect coefficient is explicit. -/
theorem smooth_clipping_energy (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hp : SmoothPair ρ A) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {a b h : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : Continuous b) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ h x)
    (hCenter : (∫ x, a x ∂weighted ρ) = 0)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    (hMassA : Real.sqrt (massSq (weighted ρ) a) ≤ C)
    (hMassB : Real.sqrt (massSq (weighted ρ) b) ≤ C)
    (hEnergyA : Real.sqrt (energy (weighted ρ) A a) ≤ C)
    (hVolumeA : Real.sqrt (s * roundGradSq n a) ≤ C) :
    clipRegionBudget n ρ A s a h ≤ 5*C * smoothFormNorm n ρ A s h +
      2 * Real.sqrt (defectFormValue (weighted ρ) A a) * (C + smoothFormNorm n ρ A s h) := by
  let τ := weighted ρ
  let S := {x : Amb n | |a x| ≤ h x}
  let M := smoothFormNorm n ρ A s h
  let D := Real.sqrt (defectFormValue τ A a)
  have hn0 : 0 < n := by omega
  have hStress : IsStress τ A := hp.2.2.1
  have hS : MeasurableSet S := (isClosed_le ha.continuous.abs hh.continuous).measurableSet
  have hHτ : ∀ᵐ x ∂τ, 0 ≤ h x := hStress.2.1.mono hh0
  have hHω : ∀ᵐ x ∂round n, 0 ≤ h x := (round_support n).mono hh0
  obtain ⟨hMassH,hEnergyH,hVolumeH⟩ := smoothFormNorm_bounds hp hs h
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have he (ε : ℝ) (hε : 0 < ε) :
      clipRegionBudget n ρ A s a h ≤ 5*C*M + 2*D*(C+M) + 3*C*ε := by
    let c := fun x ↦ monotoneClip ε (a x) (h x)
    have hc : ContDiff ℝ ∞ c := monotoneClip_smooth ε ha hh
    have hClipM : Real.sqrt (massSq τ c) ≤ 2 * (M+ε) :=
      (clip_mass_bound hp hε ha hh hHτ).trans (by linarith only [hMassH])
    have hClipE : Real.sqrt (energy τ A c) ≤ 2 * (C+M) :=
      (clip_energy_bound hp hε ha hh hHτ).trans (by linarith only [hEnergyA,hEnergyH])
    have hPairA := clip_local_energy hStress hp.2.1.continuous
      (hStress.2.2.2.1.mono (fun _ hx ↦ hx.2.1))
      (hStress.2.2.2.1.mono (fun _ hx ↦ hx.2.2.1)) hε ha hh hHτ
    have hPairW := clip_local_energy (isotropic_round_stress hn0)
      (Q := fun _ ↦ ContinuousLinearMap.id ℝ (Amb n)) continuous_const
      (Filter.Eventually.of_forall (fun _ _ _ ↦ rfl))
      (Filter.Eventually.of_forall (fun _ u ↦ real_inner_self_nonneg))
      hε ha hh hHω
    have hW : (s * ∫ x in S, ‖gradS a x‖^2 ∂round n) ≤
        (∫ x, b x * c x ∂τ) + Real.sqrt (s*roundGradSq n a) * Real.sqrt (s*roundGradSq n h) := by
      dsimp only at hPairW
      simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq] at hPairW
      apply (mul_le_mul_of_nonneg_left hPairW hs).trans_eq
      simp only [mul_add]
      rw [clip_ambientLaplacian_test hn0 hp ha hc hX, Real.sqrt_mul hs, Real.sqrt_mul hs,
        mul_mul_mul_comm, Real.mul_self_sqrt hs]
      rfl
    have hA : (∫ x in S, ⟪A x (gradient a x),gradient a x⟫ ∂τ) ≤
        mixedEnergy τ A a c + Real.sqrt (energy τ A a) * Real.sqrt (energy τ A h) := by
      have hpGrad (f g : Amb n → ℝ) :
          (fun x ↦ ⟪A x (gradS f x),gradS g x⟫) =ᵐ[τ] fun x ↦ ⟪A x (gradient f x),gradient g x⟫ :=
        hStress.2.2.2.1.mono (fun _ hx ↦ gradS_pair_eq_ambient hx)
      change (∫ x in S, ⟪A x (gradS a x),gradS a x⟫ ∂τ) ≤ _ at hPairA
      rw [setIntegral_congr_ae hS ((hpGrad a a).mono (fun _ he _ ↦ he)),
        integral_congr_ae (hpGrad a c),integral_congr_ae (hpGrad a a),
        integral_congr_ae (hpGrad h h)] at hPairA
      exact hPairA
    have hIntrinsic := intrinsic_clipping_test_le hn hp ha hc hCenter
    have hIV : mixedEnergy τ A a c ≤ C*(M+ε) + 2*D*(C+M) := by
      have h1 := mul_le_mul hMassA hClipM (Real.sqrt_nonneg _) hC
      have h2 := mul_le_mul_of_nonneg_left hClipE hD
      linarith only [hIntrinsic,h1,h2]
    have hVol : (∫ x, b x * c x ∂τ) ≤ 2*C*(M+ε) := by
      have h1 := stress_integral_mul_abs_le hStress hb hc.continuous
      have h2 := mul_le_mul hMassB hClipM (Real.sqrt_nonneg _) hC
      have h3 := le_abs_self (∫ x, b x * c x ∂τ)
      linarith only [h1,h2,h3]
    have hAC := mul_le_mul hEnergyA hEnergyH (Real.sqrt_nonneg _) hC
    have hWC := mul_le_mul hVolumeA hVolumeH (Real.sqrt_nonneg _) hC
    change (∫ x in S, ⟪A x (gradient a x),gradient a x⟫ ∂τ) +
      s * (∫ x in S, ‖gradS a x‖^2 ∂round n) ≤ _
    linarith only [hA,hW,hIV,hVol,hAC,hWC]
  change clipRegionBudget n ρ A s a h ≤ 5*C*M + 2*D*(C+M)
  refine le_of_forall_pos_le_add (fun δ hδ ↦ ?_)
  have hden : 0 < 3*C+1 := by linarith
  have hsmall := he (δ/(3*C+1)) (div_pos hδ hden)
  have hbc : 3*C * (δ/(3*C+1)) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith only [hδ]
  linarith only [hsmall,hbc]

end YauGap.Geometry
