module

public import Gap.Recovery.RestrictedScoreHeatCutoff

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Endpoint Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem Lop_comp_real (hn : 0 < n) {v : ℝ → ℝ} {u : Amb n → ℝ}
    (hv : ContDiff ℝ ∞ v) (hu : ContDiff ℝ ∞ u) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (A : Amb n → End n) :
    Lop A (v ∘ u) x = deriv v (u x)*Lop A u x-
      deriv (deriv v) (u x)*⟪A x (gradS u x),gradS u x⟫_ℝ := by
  have hV := (contDiff_infty_iff_deriv.mp hv).2
  have hG : gradS (v ∘ u) = fun x => deriv v (u x) • gradS u x :=
    funext (gradS_comp_real hv hu)
  have hD := covD_scalar_mul_tangent (u := deriv v ∘ u) (hV.comp hu) (contDiff_gradS hu)
    (proj_tangent hn hx (gradient u x))
  have hH : hessS (v ∘ u) x =
      deriv v (u x) • hessS u x+(innerSL ℝ (gradS (deriv v ∘ u) x)).smulRight (gradS u x) := by
    unfold hessS
    rw [hG]
    exact hD
  have hR : (A x).comp ((innerSL ℝ (gradS (deriv v ∘ u) x)).smulRight (gradS u x)) =
      (innerSL ℝ (gradS (deriv v ∘ u) x)).smulRight (A x (gradS u x)) := by
    ext1 y
    simp
  unfold Lop
  rw [hH,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,hR,
    ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,
    map_add,map_smul,smul_eq_mul,trace_round_rankOne,gradS_comp_real hV hu,
    real_inner_smul_left,real_inner_comm (gradS u x) (A x (gradS u x))]
  ring

private def restrictedScoreRoot (z : ℝ) := Real.smoothTransition (2*z-1/2)
private def restrictedScoreProfile (z : ℝ) := restrictedScoreRoot z^2

private theorem restrictedScoreRoot_smooth : ContDiff ℝ ∞ restrictedScoreRoot :=
  Real.smoothTransition.contDiff.comp (((contDiff_const (c := (2:ℝ))).mul contDiff_id).sub contDiff_const)

private theorem restrictedScoreProfile_smooth : ContDiff ℝ ∞ restrictedScoreProfile :=
  restrictedScoreRoot_smooth.pow 2

private theorem restrictedScoreProfile_flat (z : ℝ) (hz : z < 1/4) :
    restrictedScoreProfile z = 0 ∧ deriv restrictedScoreProfile z = 0 ∧
      deriv (deriv restrictedScoreProfile) z = 0 := by
  have hZ : ∀ w < (1/4 : ℝ), restrictedScoreProfile w = 0 := fun w hw => by
    unfold restrictedScoreProfile restrictedScoreRoot
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hw]),zero_pow (by norm_num)]
  have hE : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 z] restrictedScoreProfile :=
    (show ∀ᶠ w : ℝ in 𝓝 z, w < 1/4 from Iio_mem_nhds hz).mono fun w hw => (hZ w hw).symm
  have hD (w : ℝ) (hw : w < 1/4) : deriv restrictedScoreProfile w = 0 := by
    have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 w] restrictedScoreProfile :=
      (show ∀ᶠ a : ℝ in 𝓝 w, a < 1/4 from Iio_mem_nhds hw).mono fun a ha => (hZ a ha).symm
    exact ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq he.symm).deriv
  have hD' : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 z] deriv restrictedScoreProfile :=
    (show ∀ᶠ w : ℝ in 𝓝 z, w < 1/4 from Iio_mem_nhds hz).mono fun w hw => (hD w hw).symm
  exact ⟨hZ z hz,hD z hz,((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hD'.symm).deriv⟩

/-- A fixed fraction of scalar heat and a square transition give a smooth
cutoff with an intrinsic stress operator bound and a Fisher bound. -/
theorem smooth_restricted_score_square {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (hn : 0 < n) {A : Amb n → End n} {t : ℝ}, 0 < t →
      ∀ {f : Amb n → ℝ}, ContDiff ℝ ∞ f →
      (∀ x,‖x‖ = Real.sqrt n → 0 ≤ f x ∧ f x ≤ 1) →
      (∀ x,‖x‖ = Real.sqrt n → |lapS f x| ≤ D/t) →
      ∃ ζ : Amb n → ℝ, ContDiff ℝ ∞ ζ ∧ ∀ x,‖x‖ = Real.sqrt n → Admissible x (A x) →
        (0 ≤ ζ x ∧ ζ x ≤ 1) ∧ (f x = 1 → ζ x = 1) ∧
        (f x = 0 → ζ x = 0 ∧ gradS ζ x = 0 ∧ Lop A ζ x = 0) ∧
        ‖gradS ζ x‖^2 ≤ (K/t)*ζ x ∧ |Lop A ζ x| ≤ K/t := by
  have hf₁ := (contDiff_infty_iff_deriv.mp restrictedScoreRoot_smooth).2
  have hf₂ := (contDiff_infty_iff_deriv.mp restrictedScoreProfile_smooth).2
  have hf₃ := (contDiff_infty_iff_deriv.mp hf₂).2
  obtain ⟨M₁,hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hf₁.continuous.continuousOn
  obtain ⟨M₂,hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hf₂.continuous.continuousOn
  obtain ⟨M₃,hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hf₃.continuous.continuousOn
  have hM₁₀ : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (left_mem_Icc.mpr zero_le_one))
  have hM₂₀ : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 (left_mem_Icc.mpr zero_le_one))
  have hM₃₀ : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 (left_mem_Icc.mpr zero_le_one))
  let ε := (8*(D+1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  let K := 4*M₁^2/(2*ε)+(M₂*(D+2/ε)+M₃/(2*ε))
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n hn A t ht f hf hBox hLap
  let r := ε*t
  let P := heatApply (kernel n) r f
  let ζ := restrictedScoreProfile ∘ P
  have hr : 0 < r := mul_pos hε ht
  have hP : ContDiff ℝ ∞ P := (heat_solves hn hf).2.1 r hr
  refine ⟨ζ,restrictedScoreProfile_smooth.comp hP,?_⟩
  intro x hx hAx
  obtain ⟨hB,hClose,hL,hH,hG⟩ := round_heat_smooth_cutoff_input hn hf hBox hLap hr hx
  have hC : |P x-f x| ≤ 1/8 := hClose.trans (by
    change (ε*t)*(D/t) ≤ _
    have hεD : ε*D ≤ 1/8 := by
      dsimp only [ε]
      rw [← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < 8*(D+1))]
      linarith
    calc
      _ = ε*D := by field_simp
      _ ≤ _ := hεD)
  have hG₂ : ‖gradS P x‖^2 ≤ (2*r)⁻¹ := by
    have he := pow_le_pow_left₀ (norm_nonneg _) hG 2
    rwa [div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*r),one_pow,one_div] at he
  have hζG : gradS ζ x = deriv restrictedScoreProfile (P x) • gradS P x :=
    gradS_comp_real restrictedScoreProfile_smooth hP x
  have hζL := Lop_comp_real hn restrictedScoreProfile_smooth hP hx A
  change Lop A ζ x = _ at hζL
  have hζ (z : ℝ) : 0 ≤ restrictedScoreProfile z ∧ restrictedScoreProfile z ≤ 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  refine ⟨hζ (P x),?_,?_,?_,?_⟩
  · intro hx₁
    have hPx : 3/4 ≤ P x := by linarith only [hx₁,(abs_le.mp hC).1]
    change restrictedScoreProfile (P x) = 1
    unfold restrictedScoreProfile restrictedScoreRoot
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hPx]),one_pow]
  · intro hx₀
    have hPx : P x < 1/4 := by linarith only [hx₀,(abs_le.mp hC).2]
    obtain ⟨hV,hV',hV''⟩ := restrictedScoreProfile_flat (P x) hPx
    exact ⟨hV,by rw [hζG,hV',zero_smul],by rw [hζL,hV',hV'',zero_mul,zero_mul,sub_zero]⟩
  · have hDiff (z : ℝ) : deriv restrictedScoreProfile z = 2*restrictedScoreRoot z*deriv restrictedScoreRoot z := by
      change deriv (restrictedScoreRoot^2) z = _
      simpa only [Pi.pow_apply,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat,mul_assoc] using
        ((restrictedScoreRoot_smooth.differentiable (by simp) z).hasDerivAt.pow 2).deriv
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hM₁ (P x) hB) 2
    rw [Real.norm_eq_abs,sq_abs] at hb
    rw [hζG,hDiff,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,mul_pow]
    change 2^2*(restrictedScoreRoot (P x))^2*(deriv restrictedScoreRoot (P x))^2*‖gradS P x‖^2 ≤
      (K/t)*(restrictedScoreRoot (P x))^2
    have hX := mul_le_mul hb hG₂ (sq_nonneg _) (sq_nonneg _)
    have hY := mul_le_mul_of_nonneg_left hX (show 0 ≤ (4:ℝ)*(restrictedScoreRoot (P x))^2 by positivity)
    have hConst : (4*M₁^2/(2*ε))/t ≤ K/t :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht.le
    have hZ := mul_le_mul_of_nonneg_right hConst (sq_nonneg (restrictedScoreRoot (P x)))
    have heq : (4*(restrictedScoreRoot (P x))^2)*(M₁^2*(2*r)⁻¹) =
        ((4*M₁^2/(2*ε))/t)*(restrictedScoreRoot (P x))^2 := by
      dsimp only [r]
      field_simp
    rw [heq] at hY
    nlinarith only [hY,hZ]
  · rw [hζL]
    have hA := abs_Lop_le_lap_hess hn hx hAx P
    have hP₀ : |Lop A P x| ≤ D/t+2/r := hA.trans (add_le_add hL hH)
    have hAq : |⟪A x (gradS P x),gradS P x⟫_ℝ| ≤ ‖gradS P x‖^2 := by
      rw [abs_of_nonneg (hAx.2.2.1 _)]
      exact hAx.2.2.2.1 _
    have h₂ : |deriv restrictedScoreProfile (P x)| ≤ M₂ := hM₂ (P x) hB
    have h₃ : |deriv (deriv restrictedScoreProfile) (P x)| ≤ M₃ := hM₃ (P x) hB
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h₂ hP₀ (abs_nonneg _) hM₂₀)
      (mul_le_mul h₃ (hAq.trans hG₂) (abs_nonneg _) hM₃₀)).trans ?_
    have he : M₂*(D/t+2/r)+M₃*(2*r)⁻¹ = (M₂*(D+2/ε)+M₃/(2*ε))/t := by
      dsimp only [r]
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht.le

end YauGap.Recovery
