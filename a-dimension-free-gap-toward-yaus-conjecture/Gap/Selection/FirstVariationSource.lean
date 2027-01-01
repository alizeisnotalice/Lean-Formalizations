module

public import Gap.Selection.FirstVariationDensity
public import Gap.Geometry.RoundHeatGradient

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery

variable {n : ℕ} {σ : Measure (Amb n)} {A : Amb n → End n} {F : Amb n → Amb n}

theorem finite_weightedKernel_smooth [IsFiniteMeasure σ]
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n)
    {k : Amb n → Amb n → ℝ} (hk : ContDiff ℝ ∞ (Function.uncurry k))
    {w : Amb n → ℝ} (hw : Integrable w σ) :
    ContDiff ℝ ∞ (fun x => ∫ y, w y • k x y ∂σ) := by
  let g := hw.1.mk w
  have he : w =ᵐ[σ] g := hw.1.ae_eq_mk
  have hg := hw.congr he
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hSup : ∀ᵐ y ∂σ, y ∈ S := hσ.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
  have h := contDiffOn_weighted_integral_compact_support σ (isCompact_sphere (0 : Amb n) _)
    hSup isOpen_univ hk.contDiffOn hg hw.1.measurable_mk
  rw [contDiffOn_univ] at h
  have hEq : (fun x => ∫ y, w y • k x y ∂σ) = fun x => ∫ y, k x y * g y ∂σ := by
    funext x
    exact integral_congr_ae (he.mono fun y hy => by
      change w y * k x y = k x y * g y
      rw [hy,mul_comm])
  rw [hEq]
  exact h

/-- Signed source from the first variation when the complementary score is
inserted in the heat density equation. -/
def firstVariationSource (σ : Measure (Amb n)) (F : Amb n → Amb n) (t : ℝ) (x : Amb n) :=
  ∫ y, ⟪F y,gradS (kernel n t x) y⟫_ℝ ∂σ

set_option maxHeartbeats 800000 in
theorem firstVariationSource_smooth [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) (hF : Integrable F σ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (firstVariationSource σ F t) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let w (j : Fin (n+2)) (y : Amb n) := ⟪b j,F y⟫_ℝ
  let k (j : Fin (n+2)) (x y : Amb n) := ⟪b j,roundGradKernel (kernel n t) (y,x)⟫_ℝ
  have hSym (x y : Amb n) : gradS (kernel n t x) y = roundGradKernel (kernel n t) (y,x) := by
    change gradS (kernel n t x) y = gradS (fun z => kernel n t z x) y
    rw [show (fun z => kernel n t z x) = kernel n t x from funext fun z => kernel_symm t z x]
  have hW (j : Fin (n+2)) : Integrable (w j) σ := (innerSL ℝ (b j)).integrable_comp hF
  have hK (j : Fin (n+2)) : ContDiff ℝ ∞ (Function.uncurry (k j)) :=
    contDiff_const.inner ℝ ((roundGradKernel_contDiff (kernel_smooth hn ht)).comp
      (contDiff_snd.prodMk contDiff_fst))
  have hJ (j : Fin (n+2)) :
      ContDiff ℝ ∞ (fun x => ∫ y, w j y • k j x y ∂σ) :=
    finite_weightedKernel_smooth hσ (hK j) (hW j)
  have hI (x : Amb n) (j : Fin (n+2)) :
      Integrable (fun y => w j y • k j x y) σ := by
    have hCom : Continuous (fun y : Amb n => (x,y)) := continuous_const.prodMk continuous_id
    have hΓ : Continuous (fun y : Amb n => roundGradKernel (kernel n t) (y,x)) :=
      (roundGradKernel_contDiff (n := n) (k := kernel n t) (kernel_smooth hn ht)).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hkx : Continuous (k j x) := continuous_const.inner hΓ
    exact integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
      (hσ.mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy) (F := k j x) hkx.continuousOn (hW j)
  have hEq : firstVariationSource σ F t = fun x => ∑ j, ∫ y, w j y • k j x y ∂σ := by
    funext x
    rw [← integral_finsetSum _ (fun j _ => hI x j)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change ⟪F y,gradS (kernel n t x) y⟫_ℝ = _
      rw [hSym]
      simpa only [w,k,smul_eq_mul,real_inner_comm (b _) (F y),real_inner_comm (b _) (roundGradKernel _ _)] using
        (b.sum_inner_mul_inner (F y) (roundGradKernel (kernel n t) (y,x))).symm
  rw [hEq]
  exact ContDiff.sum fun j _ => hJ j

set_option maxHeartbeats 1600000 in
theorem firstVariationSource_pairing [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) (hF : Integrable F σ) {t : ℝ} (ht : 0 < t)
    {φ : Amb n → ℝ} (hφ : Continuous φ) :
    (∫ x, φ x * firstVariationSource σ F t x ∂round n) =
      ∫ y, ⟪F y,gradS (heatApply (kernel n) t φ) y⟫_ℝ ∂σ := by
  let k := kernel n t
  let Γ (p : Amb n × Amb n) := roundGradKernel k (p.2,p.1)
  let H (p : Amb n × Amb n) := ⟪F p.2,φ p.1 • Γ p⟫_ℝ
  have hΓ : Continuous Γ :=
    (roundGradKernel_contDiff (kernel_smooth hn ht)).continuous.comp (continuous_snd.prodMk continuous_fst)
  have hQ : Continuous (fun p : Amb n × Amb n => φ p.1 • Γ p) :=
    (hφ.comp continuous_fst).smul hΓ
  let μ := (round n).prod σ
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hSup : ∀ᵐ p ∂μ, p ∈ S ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_sphere.measurableSet.prod isClosed_sphere.measurableSet)).2
      ((round_support n).mono fun x hx => hσ.mono fun y hy =>
        ⟨mem_sphere_zero_iff_norm.mpr hx,mem_sphere_zero_iff_norm.mpr hy⟩)
  obtain ⟨M,hM⟩ := ((isCompact_sphere (0 : Amb n) (Real.sqrt n)).prod
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))).exists_bound_of_continuousOn hQ.continuousOn
  have hH : Integrable H μ := by
    refine ((hF.norm.comp_snd (round n)).const_mul M).mono' ?_ ?_
    · exact ((hF.comp_snd (round n)).aestronglyMeasurable.inner hQ.aestronglyMeasurable)
    · filter_upwards [hSup] with p hp
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM p hp) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hφI := (isotropic_round_stress hn).integrable hφ
  have hHeat : heatApply (kernel n) t φ = fun y => ∫ x, φ x • k y x ∂round n := by
    funext y
    rw [heatApply,ite_eq_right ht.ne']
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hPairs (y : Amb n) : (∫ x, H (x,y) ∂round n) =
      ⟪F y,gradS (heatApply (kernel n) t φ) y⟫_ℝ := by
    let B : Amb n →L[ℝ] ℝ := innerSL ℝ (F y)
    let f : Amb n → Amb n := fun x => φ x • Γ (x,y)
    have hCom : Continuous (fun x : Amb n => (x,y)) := continuous_id.prodMk continuous_const
    have hf : Continuous f := hφ.smul (hΓ.comp hCom)
    have hfi : Integrable f (round n) := (isotropic_round_stress hn).integrable hf
    have hGrad : gradS (heatApply (kernel n) t φ) y = ∫ x, f x ∂round n := by
      rw [hHeat]
      exact roundGrad_weighted_integral (k := k) (kernel_smooth hn ht) hφI y
    rw [hGrad]
    exact B.integral_comp_comm (φ := f) hfi
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂σ ∂round n := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change φ x * (∫ y, ⟪F y,gradS (kernel n t x) y⟫_ℝ ∂σ) = ∫ y, H (x,y) ∂σ
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change φ x*⟪F y,gradS (kernel n t x) y⟫_ℝ = ⟪F y,φ x • Γ (x,y)⟫_ℝ
          have hSym : Γ (x,y) = gradS (kernel n t x) y := by
            change gradS (fun z => kernel n t z x) y = gradS (kernel n t x) y
            rw [show (fun z => kernel n t z x) = kernel n t x from funext fun z => kernel_symm t z x]
          rw [real_inner_smul_right,hSym]
    _ = ∫ y, ∫ x, H (x,y) ∂round n ∂σ := integral_integral_swap hH
    _ = _ := integral_congr_ae (ae_of_all _ hPairs)

theorem firstVariation_F_integrable [IsFiniteMeasure σ] {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) : Integrable F σ :=
  hσ.2.2.2.2.1.integrable (by norm_num)

theorem firstVariation_F_norm_sq_integrable [IsFiniteMeasure σ] {budget : ℝ}
    (hσ : HasFirstVariationStress σ A F budget) :
    Integrable (fun x => ‖F x‖^2) σ :=
  (memLp_two_iff_integrable_sq_norm hσ.2.2.2.2.1.aestronglyMeasurable).mp hσ.2.2.2.2.1

/-- The signed heat source has the required dimension-free L¹ budget.
The bounded tests approximating its sign are globally smooth. -/
theorem firstVariationSource_L1_bound (hn : 0 < n) {budget : ℝ} (hK : 0 ≤ budget)
    (hσ : HasFirstVariationStress σ A F budget) {t : ℝ} (ht : 0 < t) :
    (∫ x, |firstVariationSource σ F t x| ∂round n) ≤ budget/Real.sqrt t := by
  letI : IsFiniteMeasure σ := hσ.1
  let g := firstVariationSource σ F t
  have hF := firstVariation_F_integrable hσ
  have hF₂ := firstVariation_F_norm_sq_integrable hσ
  have hg := firstVariationSource_smooth hn hσ.2.1 hF ht
  have hN : (∫ y, ‖F y‖ ∂σ) ≤ budget := by
    have hYoung := integral_mono hF.norm ((integrable_const (1:ℝ)).add hF₂)
      (fun y => show ‖F y‖ ≤ 1+‖F y‖^2 from by nlinarith only [sq_nonneg (‖F y‖-1)])
    change (∫ y, ‖F y‖ ∂σ) ≤ ∫ y, 1+‖F y‖^2 ∂σ at hYoung
    rw [integral_add (integrable_const (1:ℝ)) hF₂,integral_const,smul_eq_mul,mul_one] at hYoung
    exact hYoung.trans hσ.2.2.2.2.2.2.1
  have hRate : 0 < Real.sqrt (2*t) := Real.sqrt_pos.2 (by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  let h (x : Amb n) := Real.sqrt (g x^2+ε^2)
  let φ (x : Amb n) := g x/h x
  have hh₀ (x : Amb n) : 0 < h x := Real.sqrt_pos.2 (by
    change 0 < g x^2+ε^2
    positivity)
  have hh : ContDiff ℝ ∞ h := ((hg.pow 2).add contDiff_const).sqrt
    (fun x => (show 0 < g x^2+ε^2 by positivity).ne')
  have hφ : ContDiff ℝ ∞ φ := hg.div hh (fun x => (hh₀ x).ne')
  have hφb (x : Amb n) : |φ x| ≤ 1 := by
    have hhx : |g x| ≤ h x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    rw [show |φ x| = |g x|/h x by rw [abs_div,abs_of_pos (hh₀ x)]]
    exact (div_le_one (hh₀ x)).mpr hhx
  let u := heatApply (kernel n) t φ
  have hDu : ∀ᵐ y ∂σ, ‖gradS u y‖ ≤ (1 : ℝ)/Real.sqrt (2*t) :=
    hσ.2.1.mono fun y hy => round_heat_pointwise_gradient_sup hn ht zero_le_one hφ hy
      (fun x _ => hφb x)
  have hL : Integrable (fun y => ⟪F y,gradS u y⟫_ℝ) σ := by
    refine (hF.norm.div_const (Real.sqrt (2*t))).mono'
      (hF.aestronglyMeasurable.inner
        (Geometry.contDiff_gradS ((actual_heat_kernel hn).2.2.2 φ hφ |>.2.1 t ht)).continuous.aestronglyMeasurable)
      ?_
    filter_upwards [hDu] with y hy
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (by ring))
  have hB : (∫ x, φ x * g x ∂round n) ≤ budget/Real.sqrt t := by
    rw [firstVariationSource_pairing hn hσ.2.1 hF ht hφ.continuous]
    have he := integral_mono_ae hL (hF.norm.div_const (Real.sqrt (2*t))) (hDu.mono fun y hy =>
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (by ring)))
    rw [integral_div] at he
    exact he.trans ((div_le_div_of_nonneg_right hN hRate.le).trans
      (div_le_div_of_nonneg_left hK (Real.sqrt_pos.2 ht)
        (Real.sqrt_le_sqrt (by linarith only [ht]))))
  have hPoint (x : Amb n) : |g x| ≤ φ x*g x+ε := by
    have hS (x : Amb n) : (h x)^2 = (g x)^2 + ε^2 := Real.sq_sqrt (by positivity)
    have hUp : h x ≤ |g x|+ε := by
      apply (sq_le_sq₀ (hh₀ x).le (by positivity)).mp
      rw [hS]
      have heq : (|g x| + ε)^2 = (g x)^2 + ε^2 + 2*|g x| * ε := by
        rw [add_sq,sq_abs]
        ring
      rw [heq]
      exact le_add_of_nonneg_right (by positivity)
    have hLo : |g x| ≤ h x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hYoung := mul_le_mul (show h x-|g x| ≤ ε by linarith only [hUp]) hLo
      (abs_nonneg _) hε.le
    have h' : |g x| * h x ≤ (g x)^2+ε*h x := by
      rw [sub_mul,← pow_two (|g x|),sq_abs] at hYoung
      nlinarith only [hYoung]
    have heq : φ x * g x + ε = ((g x)^2+ε*h x)/h x := by
      change g x/h x*g x+ε = _
      field_simp [(hh₀ x).ne']
    rw [heq,le_div_iff₀ (hh₀ x)]
    exact h' 
  have hR := isotropic_round_stress hn
  have he := integral_mono (hR.integrable hg.continuous.abs)
    ((hR.integrable (hφ.continuous.mul hg.continuous)).add (integrable_const ε)) hPoint
  have hAdd : (∫ x, φ x*g x+ε ∂round n) =
      (∫ x, φ x*g x ∂round n) + ∫ _ : Amb n, ε ∂round n :=
    integral_add (hR.integrable (hφ.continuous.mul hg.continuous)) (integrable_const ε)
  change (∫ x, |g x| ∂round n) ≤ ∫ x, φ x*g x+ε ∂round n at he
  rw [hAdd] at he
  have hFinal := he.trans (add_le_add hB (le_refl (∫ _ : Amb n, ε ∂round n)))
  simpa only [integral_const,probReal_univ,one_smul] using hFinal

end YauGap.Selection
