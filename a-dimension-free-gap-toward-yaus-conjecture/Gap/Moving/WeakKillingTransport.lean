module

public import Gap.Moving.WeakKilling
public import Gap.Moving.WeakObstacleSource
public import Gap.Moving.KernelSpatialTransport

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem stressHeatApply_fderiv_Killing (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {F : Amb n → ℝ} (hF : Integrable F (weighted ρ)) (x a b : Amb n) :
    fderiv ℝ (fun z => stressHeatApply (weighted ρ) F t z) x (planeKilling a b x) =
      -(∫ y, F y * fderiv ℝ (kernel n t x) y (planeKilling a b y) ∂weighted ρ) := by
  let τ := weighted ρ
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hτS : ∀ᵐ y ∂τ, y ∈ S := by
    simpa only [τ,S,Metric.mem_sphere,dist_zero_right] using h.2.2.1.2.1
  have hK : ContDiffOn ℝ 1 (Function.uncurry (kernel n t)) (univ ×ˢ S) :=
    ((kernel_smooth hn ht).of_le (by simp)).contDiffOn
  have hDAll : ContinuousOn (Function.uncurry (fun r y => fderiv ℝ (fun r' => kernel n t r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hI := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
    hτS (hDAll.uncurry_left x (mem_univ x)) hF
  rw [(stressHeatApply_hasFDerivAt hn h ht hF x).fderiv]
  let ev := ContinuousLinearMap.apply ℝ ℝ (planeKilling a b x)
  change ev (∫ y, F y • fderiv ℝ (fun z => kernel n t z y) x ∂τ) = _
  rw [← ev.integral_comp_comm hI, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ev (F y • fderiv ℝ (fun z => kernel n t z y) x) =
      -(F y * fderiv ℝ (kernel n t x) y (planeKilling a b y))
    rw [map_smul]
    change F y * fderiv ℝ (fun z => kernel n t z y) x (planeKilling a b x) = _
    rw [kernel_partial_Killing hn ht x y a b]
    exact mul_neg _ _

theorem stressHeatApply_quartic_Killing (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    (u : RoundDomain n) (b M : ℝ) (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (x a d : Amb n) :
    let K := kernel n t x
    let F := obstacleWeight b (weightedH2Value p u)
    let S := planeKilling a d
    fderiv ℝ (fun z => stressHeatApply (weighted ρ) F t z) x (S x) =
      (∫ y, K y * ⟪obstacleWeightedGrad b p u y,A y (S y)⟫_ℝ ∂weighted ρ) -
        ∫ y, F y * ⟪gradS K y,complement A y (S y)⟫_ℝ ∂weighted ρ := by
  let K := kernel n t x
  let F := obstacleWeight b (weightedH2Value p u)
  let S := planeKilling a d
  let τ := weighted ρ
  have hF := obstacleWeight_integrable p h u b M hu
  have hK : ContDiff ℝ ∞ K := kernel_slice hn ht x
  have hA : Continuous (fun y => fderiv ℝ K y (A y (S y))) :=
    (hK.continuous_fderiv (by simp)).clm_apply (h.2.1.continuous.clm_apply S.continuous)
  have hB : Continuous (fun y => fderiv ℝ K y (complement A y (S y))) :=
    (hK.continuous_fderiv (by simp)).clm_apply
      ((continuous_complement h.2.1.continuous).clm_apply S.continuous)
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round h.2.2.1.2.1 hA.continuousOn
  obtain ⟨C₂,hC₂⟩ := norm_ae_bounded_round h.2.2.1.2.1 hB.continuousOn
  have hAi := hF.mul_bdd hA.aestronglyMeasurable hC₁
  have hBi := hF.mul_bdd hB.aestronglyMeasurable hC₂
  have hsplit : (∫ y, F y * fderiv ℝ K y (S y) ∂τ) =
      (∫ y, F y * fderiv ℝ K y (A y (S y)) ∂τ) +
      ∫ y, F y * fderiv ℝ K y (complement A y (S y)) ∂τ := by
    rw [← integral_add hAi hBi]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have hsum : A y (S y) + complement A y (S y) = S y := by
        have htang : ⟪y,S y⟫_ℝ = 0 := (real_inner_comm _ _).trans (planeKilling_tangent a d y)
        have hp : proj y (S y) = S y := by rw [proj_apply,htang,zero_smul,smul_zero,sub_zero]
        change A y (S y) + (proj y (S y) - A y (S y)) = S y
        rw [hp,add_sub_cancel]
      change F y * fderiv ℝ K y (S y) =
        F y * fderiv ℝ K y (A y (S y)) + F y * fderiv ℝ K y (complement A y (S y))
      rw [← mul_add, ← map_add, hsum]
  have hNB : (∫ y, F y * fderiv ℝ K y (complement A y (S y)) ∂τ) =
      ∫ y, F y * ⟪gradS K y,complement A y (S y)⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hAy
    have hB0 : complement A y y = 0 := by
      change proj y y - A y y = 0
      rw [proj_apply_radial_zero hn hy,hAy.1,sub_zero]
    have htang : ⟪y,complement A y (S y)⟫_ℝ = 0 := by
      rw [← complement_symmetric hAy,hB0,inner_zero_left]
    change F y * fderiv ℝ K y (complement A y (S y)) = _
    have he : fderiv ℝ K y (complement A y (S y)) =
        ⟪gradS K y,complement A y (S y)⟫_ℝ :=
      (inner_gradS_tangent htang).symm.trans (real_inner_comm _ _)
    rw [he]
  have hGreen := weak_Killing_IBP_quartic p h u b M hu a d hK
  change fderiv ℝ (fun z => stressHeatApply τ F t z) x (S x) = _
  rw [stressHeatApply_fderiv_Killing hn h ht hF x a d]
  change -(∫ y, F y * fderiv ℝ K y (S y) ∂τ) = _
  rw [hsplit,hNB]
  change (∫ y, F y * fderiv ℝ K y (A y (S y)) ∂τ) = _ at hGreen
  rw [hGreen]
  ring

end YauGap.Moving
