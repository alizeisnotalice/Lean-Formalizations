module

public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Angular.WeakChargeMixedGreen
public import Gap.Angular.WeakHOneProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Metric Geometry Moving Selection Endpoint Heat Transport
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Green's identity for the genuine volume H¹ graph, the weighted
stationary stress and a smooth scalar test. -/
theorem volumeHOne_stress_green_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {f : Amb n → ℝ} {df : Amb n → Amb n} (hf : VolumeHOne f df)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x,f x*Lop A g x ∂weighted ρ) = ∫ x,⟪A x (df x),gradS g x⟫_ℝ ∂weighted ρ := by
  let J := smoothRoundH2 (round n) (round_support n) g hg
  let F := hf.1.toLp f
  have hEq := weakChargeMixed_green_HOne hn h hf J
  have hF := (weakCharge_representatives h hf.1.coeFn_toLp).1
  have hRep := roundH2L_smooth_ae (τ := round n) (hτ := round_support n) hg h.2.1.continuous
  have hLeft : weakChargeMixed h F J = ∫ x,f x*Lop A g x ∂weighted ρ := by
    rw [weakChargeMixed,L2.inner_def,weighted_integral_eq_mul h]
    apply integral_congr_ae
    filter_upwards [hF,hRep] with x hx hy
    change ⟪weakChargeLoad h F x,roundH2L A h.2.1.continuous J x⟫_ℝ = ρ x*(f x*Lop A g x)
    rw [hx,hy]
    change Lop A g x*(ρ x*f x) = _
    ring
  have hApprox : roundH2Gradient J =ᵐ[round n] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).coeFn_toLp
  rw [← hLeft,hEq]
  apply integral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hApprox] with x hx
  rw [hx]

variable {s : ℝ} {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}

/-- Differential of a common weight multiplied by a smooth cutoff.
The true weak stress current appears with the signed coefficient two. -/
theorem common_score_weak_product (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {χ f : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    (∫ x,Lop A f x*(Q.weight x*χ x) ∂weighted ρ) =
      ∫ x,f x*(χ x*commonStressSource Q x+Q.weight x*Lop A χ x-
        2*⟪commonGradient Q x,A x (gradS χ x)⟫_ℝ) ∂weighted ρ := by
  let τ := weighted ρ
  let W := Q.weight
  let D := commonGradient Q
  let L := commonStressSource Q
  have hW := actual_common_weight_HOne Q hs
  have hχa (δ : ℝ) (hδ : 0 < δ) : ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-g x| ≤ δ ∧ ‖gradS χ x-gradS g x‖ ≤ δ :=
    ⟨χ,hχ,fun _ _ => by simp [hδ.le]⟩
  have hfa (δ : ℝ) (hδ : 0 < δ) : ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt n → |f x-g x| ≤ δ ∧ ‖gradS f x-gradS g x‖ ≤ δ :=
    ⟨f,hf,fun _ _ => by simp [hδ.le]⟩
  have hMain := volumeHOne_stress_green_smooth hn h (volumeHOne_mul_smooth hW hχ) hf
  have hCut := common_cutoff_energy_identity Q hs hχa hfa
  have hSecond := volumeHOne_stress_green_smooth hn h (volumeHOne_mul_smooth hW hf) hχ
  let C := fun x => ⟪D x,A x (gradS χ x)⟫_ℝ
  let V := fun x => ⟪gradS χ x,A x (gradS f x)⟫_ℝ
  have hAdm := h.2.2.1.2.2.2.1
  have hOne : (fun x => ⟪A x (χ x • D x+W x • gradS χ x),gradS f x⟫_ℝ) =ᵐ[τ]
      (fun x => ⟪χ x • D x+W x • gradS χ x,A x (gradS f x)⟫_ℝ) :=
    hAdm.mono fun _ hx => hx.2.1 _ _
  have hTwo : (fun x => ⟪A x (f x • D x+W x • gradS f x),gradS χ x⟫_ℝ) =ᵐ[τ]
      fun x => f x*C x+W x*V x := by
    filter_upwards [hAdm] with x hx
    change ⟪A x (f x • D x+W x • gradS f x),gradS χ x⟫_ℝ = _
    rw [map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hx.2.1 (D x)]
    change _ = f x*⟪D x,A x (gradS χ x)⟫_ℝ+W x*⟪gradS χ x,A x (gradS f x)⟫_ℝ
    rw [real_inner_comm (A x (gradS f x)) (gradS χ x)]
  have hSupp : ∀ᵐ x ∂τ, x ∈ sphere (0:Amb n) (Real.sqrt n) :=
    h.2.2.1.2.1.mono fun x hx => mem_sphere_zero_iff_norm.mpr hx
  have hWi := commonWeight_integrable Q hs
  have hDi := commonGradient_integrable Q hs
  have hLi := commonStressSource_integrable Q hs
  have hin {u v : Amb n → ℝ} (hu : Integrable u τ) (hv : Continuous v) :
      Integrable (fun x => v x*u x) τ := by
    have he := integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hSupp hv.continuousOn hu
    exact he.congr (ae_of_all _ fun x => mul_comm _ _)
  have hCInt : Integrable C τ := by
    have hCont : Continuous (fun x => A x (gradS χ x)) :=
      h.2.1.continuous.clm_apply (contDiff_gradS hχ).continuous
    obtain ⟨B,hB⟩ := norm_ae_bounded_round h.2.2.1.2.1 hCont.continuousOn
    refine (hDi.norm.const_mul (max 0 B)).mono' (hDi.aestronglyMeasurable.inner hCont.aestronglyMeasurable) ?_
    exact hB.mono fun x hx => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hx.trans (le_max_right 0 B)) (norm_nonneg (D x))).trans_eq (mul_comm _ _))
  have hFC : Integrable (fun x => f x*C x) τ := hin hCInt hf.continuous
  have hWV : Integrable (fun x => W x*V x) τ := by
    have hV : Continuous V := (contDiff_gradS hχ).continuous.inner
      (h.2.1.continuous.clm_apply (contDiff_gradS hf).continuous)
    exact (hin hWi hV).congr (ae_of_all _ fun _ => mul_comm _ _)
  have hLχ : Integrable (fun x => f x*(χ x*L x)) τ := hin (hin hLi hχ.continuous) hf.continuous
  have hLopχ : Integrable (fun x => f x*(W x*Lop A χ x)) τ := by
    have hInt := hin (hin hWi (continuous_Lop h.2.1.continuous hχ)) hf.continuous
    exact hInt.congr (ae_of_all _ fun x => by
      change f x*(Lop A χ x*W x) = f x*(W x*Lop A χ x)
      rw [mul_comm (Lop A χ x)])
  change (∫ x,(W x*χ x)*Lop A f x ∂τ) = _ at hMain
  rw [integral_congr_ae hOne,hCut] at hMain
  change (∫ x,(W x*f x)*Lop A χ x ∂τ) = _ at hSecond
  rw [integral_congr_ae hTwo,integral_add hFC hWV] at hSecond
  have hMainL : (∫ x,(W x*χ x)*Lop A f x ∂τ) = ∫ x,Lop A f x*(W x*χ x) ∂τ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => mul_comm _ _)
  have hMainR : (∫ x,L x*(χ x*f x) ∂τ) = ∫ x,f x*(χ x*L x) ∂τ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by ring)
  have hSecondL : (∫ x,(W x*f x)*Lop A χ x ∂τ) = ∫ x,f x*(W x*Lop A χ x) ∂τ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by ring)
  rw [hMainL,hMainR] at hMain
  rw [hSecondL] at hSecond
  change _ = ∫ x,f x*(χ x*L x+W x*Lop A χ x-2*C x) ∂τ
  simp_rw [mul_sub,mul_add,show ∀ x, f x*(2*C x) = 2*(f x*C x) by intro x; ring]
  have hSplit :
      (∫ x,f x*(χ x*L x)+f x*(W x*Lop A χ x)-2*(f x*C x) ∂τ) =
        ((∫ x,f x*(χ x*L x) ∂τ)+(∫ x,f x*(W x*Lop A χ x) ∂τ))-2*(∫ x,f x*C x ∂τ) := by
    have he := integral_sub (hLχ.add hLopχ) (hFC.const_mul 2)
    simp only [Pi.add_apply,integral_const_mul] at he
    exact he.trans (congrArg (fun z => z-2*(∫ x,f x*C x ∂τ)) (integral_add hLχ hLopχ))
  rw [hSplit]
  change (∫ x,Lop A f x*(W x*χ x) ∂τ) = (∫ x,f x*(χ x*L x) ∂τ)-
    (∫ x,f x*C x ∂τ)+(∫ x,W x*V x ∂τ) at hMain
  linarith only [hMain,hSecond]

end YauGap.Recovery
