module

public import Gap.Selection.FirstVariationDensity
public import Gap.Angular.KillingStationarity

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery

variable {n : ℕ} {σ : Measure (Amb n)} {A : Amb n → End n} {F : Amb n → Amb n}

/-- Radius-normalized Killing field used in Proposition 3.2. -/
def densityKilling (x v : Amb n) : End n := (n : ℝ)⁻¹ • planeKilling x v

theorem densityKilling_tangent (x v y : Amb n) :
    ⟪densityKilling x v y,y⟫_ℝ = 0 := by
  change ⟪(n : ℝ)⁻¹ • planeKilling x v y,y⟫_ℝ = 0
  rw [real_inner_smul_left,planeKilling_tangent,mul_zero]

/-- The sum of the two derivatives along a simultaneous rotation of both
arguments of the actual scalar heat kernel vanishes. -/
theorem kernel_killing_derivative (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x y v : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : ⟪v,x⟫_ℝ = 0) :
    ⟪gradS (fun z => Heat.kernel n t z y) x,v⟫_ℝ =
      -⟪gradS (Heat.kernel n t x) y,densityKilling x v y⟫_ℝ := by
  have ha (z : Amb n) : Heat.kernel n t z y = Heat.kernel n t y z := kernel_symm t z y
  rw [funext ha]
  have hv₀ : proj x v = v := by
    simp only [proj_apply,show ⟪x,v⟫_ℝ = 0 from (real_inner_comm v x).trans hv,
      zero_smul,smul_zero,sub_zero]
  have hT : proj y (densityKilling x v y) = densityKilling x v y := by
    simp only [proj_apply,(real_inner_comm (densityKilling x v y) y).trans (densityKilling_tangent x v y),
      zero_smul,smul_zero,sub_zero]
  simp only [gradS, proj_inner_swap, hv₀, hT]
  have hP : Differentiable ℝ (profile n t) := (series_smooth hn _ _ ht).differentiable (by simp)
  change ⟪gradient (profile n t ∘ coord y) x,v⟫_ℝ =
    -⟪gradient (profile n t ∘ coord x) y,densityKilling x v y⟫_ℝ
  rw [gradient_coord_comp hP,gradient_coord_comp hP,real_inner_smul_left,real_inner_smul_left,
    coord_comm y x]
  unfold axis densityKilling
  change deriv (profile n t) (coord x y) * ⟪(2*(n:ℝ))⁻¹ • y,v⟫_ℝ =
    -(deriv (profile n t) (coord x y) * ⟪(2*(n:ℝ))⁻¹ • x,(n:ℝ)⁻¹ • planeKilling x v y⟫_ℝ)
  rw [planeKilling_apply,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    (real_inner_comm v x).trans hv,real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [real_inner_comm y v]
  field_simp
  ring

theorem firstVariation_killing_ibp {budget : ℝ} (hσ : HasFirstVariationStress σ A F budget)
    {k : Amb n → ℝ} (hk : ContDiff ℝ ∞ k) (x v : Amb n) :
    -(∫ y, ⟪gradS k y,A y (densityKilling x v y)⟫_ℝ ∂σ) =
      ∫ y, k y * ⟪F y,densityKilling x v y⟫_ℝ ∂σ := by
  let L := densityKilling x v
  let φ (y : Amb n) := (k y * (n : ℝ)⁻¹) • planeKilling x v y
  have hφ : ContDiff ℝ ∞ φ := (hk.mul contDiff_const).smul (planeKilling x v).contDiff
  have hTest := hσ.2.2.2.2.2.2.2 φ hφ
    (fun y _ => by simp only [φ,real_inner_smul_left,planeKilling_tangent,mul_zero])
  have he : (fun y => stressDivTest A φ y) =ᵐ[σ] fun y => ⟪gradS k y,A y (L y)⟫_ℝ := by
    filter_upwards [hσ.2.2.2.1] with y hA
    change stressDivTest A (fun z => (k z * (n : ℝ)⁻¹) • planeKilling x v z) y = _
    rw [stressDivTest_smulKilling ((hk.mul contDiff_const).differentiable (by simp) y) hA.2.1,
      fderiv_mul_const (hk.differentiable (by simp) y)]
    change (n : ℝ)⁻¹ * fderiv ℝ k y (A y (planeKilling x v y)) =
      ⟪proj y (gradient k y),A y ((n : ℝ)⁻¹ • planeKilling x v y)⟫_ℝ
    have hPA (z : Amb n) : proj y (A y z) = A y z :=
      DFunLike.congr_fun (proj_comp_of_admissible hA) z
    rw [← inner_gradient_left,proj_inner_swap,hPA,map_smul,real_inner_smul_right]
  rw [integral_congr_ae he] at hTest
  refine hTest.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ⟪F y,(k y*(n : ℝ)⁻¹) • planeKilling x v y⟫_ℝ =
      k y*⟪F y,(n : ℝ)⁻¹ • planeKilling x v y⟫_ℝ
    rw [real_inner_smul_right,real_inner_smul_right,mul_assoc]

set_option maxHeartbeats 500000 in
theorem finite_round_grad_heat_density_pair [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) (x v : Amb n) :
    ⟪gradS (fun z => ∫ y, Heat.kernel n t z y ∂σ) x,v⟫_ℝ =
      ∫ y, ⟪gradS (fun z => Heat.kernel n t z y) x,v⟫_ℝ ∂σ := by
  let Γ := roundGradKernel (Heat.kernel n t)
  let g : Amb n → Amb n := fun y => Γ (x,y)
  have hg : Continuous g := (roundGradKernel_contDiff (n := n) (k := Heat.kernel n t)
    (kernel_smooth hn ht)).continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable g σ := (finite_round_param hσ).integrable (f := g) hg
  let B : Amb n →L[ℝ] ℝ := innerSL ℝ v
  have hEval (u : Amb n) : ⟪u,v⟫_ℝ = B u := real_inner_comm v u
  have hGrad : gradS (fun z => ∫ y, Heat.kernel n t z y ∂σ) x = ∫ y, g y ∂σ :=
    finite_round_grad_heat_density (σ := σ) hn hσ ht x
  calc
    _ = B (∫ y, g y ∂σ) := (hEval _).trans (congrArg B hGrad)
    _ = ∫ y, B (g y) ∂σ := (B.integral_comp_comm (φ := g) hi).symm
    _ = ∫ y, ⟪g y,v⟫_ℝ ∂σ := integral_congr_ae (ae_of_all _ fun y => (hEval _).symm)
    _ = _ := rfl

theorem densityKilling_split_pairing (A : Amb n → End n) (k : Amb n → ℝ)
    (x v y : Amb n) :
    ⟪gradS k y,densityKilling x v y⟫_ℝ =
      ⟪gradS k y,complement A y (densityKilling x v y)⟫_ℝ +
        ⟪gradS k y,A y (densityKilling x v y)⟫_ℝ := by
  let L := densityKilling x v
  have hP : proj y (L y) = L y := by
    simp only [proj_apply,(real_inner_comm (L y) y).trans (densityKilling_tangent x v y),
      zero_smul,smul_zero,sub_zero]
  change ⟪gradS k y,L y⟫_ℝ = ⟪gradS k y,(proj y-A y) (L y)⟫_ℝ + ⟪gradS k y,A y (L y)⟫_ℝ
  have he : (proj y - A y) (L y) = proj y (L y) - A y (L y) := rfl
  rw [he, hP, inner_sub_right, sub_add_cancel]

theorem firstVariation_killing_pairing_integrable [IsFiniteMeasure σ] {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) {k : Amb n → ℝ} (hk : ContDiff ℝ ∞ k)
    (x v : Amb n) :
    Integrable (fun y => ⟪gradS k y,complement A y (densityKilling x v y)⟫_ℝ) σ ∧
    Integrable (fun y => ⟪gradS k y,A y (densityKilling x v y)⟫_ℝ) σ := by
  let L := densityKilling x v
  have hW : Continuous (fun p : Amb n × End n => gradS k p.1) :=
    (Geometry.contDiff_gradS hk).continuous.comp continuous_fst
  have hL : Continuous (fun p : Amb n × End n => L p.1) := L.continuous.comp continuous_fst
  have hP : Continuous (fun p : Amb n × End n => proj p.1 - p.2) :=
    (Geometry.contDiff_proj.continuous.comp continuous_fst).sub continuous_snd
  let P := firstVariation_stress_param hσ
  have hA : Continuous (fun p : Amb n × End n => p.2 (L p.1)) := continuous_snd.clm_apply hL
  have hB : Continuous (fun p : Amb n × End n => (proj p.1 - p.2) (L p.1)) := hP.clm_apply hL
  exact ⟨P.integrable (f := fun p => ⟪gradS k p.1,(proj p.1-p.2) (L p.1)⟫_ℝ) (hW.inner hB),
    P.integrable (f := fun p => ⟪gradS k p.1,p.2 (L p.1)⟫_ℝ) (hW.inner hA)⟩

/-- The exact first variation decomposition in each tangent direction. -/
theorem firstVariation_heat_gradient_decomposition (hn : 0 < n) {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget)
    {t : ℝ} (ht : 0 < t) {x v : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hv : ⟪v,x⟫_ℝ = 0) :
    ⟪gradS (fun z => ∫ y, Heat.kernel n t z y ∂σ) x,v⟫_ℝ =
      -(∫ y, ⟪gradS (Heat.kernel n t x) y,complement A y (densityKilling x v y)⟫_ℝ ∂σ) +
      ∫ y, Heat.kernel n t x y * ⟪F y,densityKilling x v y⟫_ℝ ∂σ := by
  letI : IsFiniteMeasure σ := hσ.1
  let k := Heat.kernel n t x
  let L := densityKilling x v
  let u (y : Amb n) := ⟪gradS k y,complement A y (L y)⟫_ℝ
  let a (y : Amb n) := ⟪gradS k y,A y (L y)⟫_ℝ
  have hk := kernel_slice hn ht x
  obtain ⟨hu,ha⟩ := firstVariation_killing_pairing_integrable hσ hk x v
  calc
    _ = ∫ y, ⟪gradS (fun z => Heat.kernel n t z y) x,v⟫_ℝ ∂σ :=
      finite_round_grad_heat_density_pair hn hσ.2.1 ht x v
    _ = ∫ y, -(u y+a y) ∂σ :=
      integral_congr_ae (ae_of_all _ fun y => (kernel_killing_derivative hn ht hx hv)
        |>.trans (congrArg Neg.neg (densityKilling_split_pairing A k x v y)))
    _ = -(∫ y,u y ∂σ) + -(∫ y,a y ∂σ) := by
      have h : (∫ y, u y+a y ∂σ) = (∫ y,u y ∂σ) + ∫ y,a y ∂σ := integral_add hu ha
      rw [integral_neg,h,neg_add]
    _ = _ := congrArg (fun g : ℝ => -(∫ y,u y ∂σ)+g) (firstVariation_killing_ibp hσ hk x v)

end YauGap.Selection
