module

public import Gap.Angular.BoundedSobolevApprox
public import Gap.Angular.WeakHOneProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem memLp_round_bdd_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Amb n → ℝ} {v : Amb n → E} (hf : AEStronglyMeasurable f (round n))
    (hv : MemLp v 2 (round n)) {M : ℝ} (hM : ∀ᵐ x ∂round n, |f x| ≤ M) :
    MemLp (fun x ↦ f x • v x) 2 (round n) := by
  apply (hv.norm.const_mul M).mono' (hf.smul hv.aestronglyMeasurable)
  filter_upwards [hM] with x hx
  change ‖f x • v x‖ ≤ M * ‖v x‖
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The strongly closed physical round H¹ graph satisfies the product
rule on bounded values. Both multipliers may be nonsmooth. -/
theorem volumeHOne_mul_bounded {u v : Amb n → ℝ} {du dv : Amb n → Amb n}
    (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (huM : ∀ᵐ x ∂round n, |u x| ≤ M) (hvN : ∀ᵐ x ∂round n, |v x| ≤ N) :
    VolumeHOne (u*v) (fun x ↦ v x • du x+u x • dv x) := by
  let μ := round n
  obtain ⟨B,hB,F,hF,hBF,hFp,hFm,hFd⟩ := volumeHOne_bounded_approx hu hM huM
  obtain ⟨C,hC,G,hG,hCG,hGp,hGm,hGd⟩ := volumeHOne_bounded_approx hv hN hvN
  let f j := F j*G j
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := (hF j).mul (hG j)
  have hV (j : ℕ) : MemLp (G j) 2 μ := memLp_roundSupport (round_support n) (hG j).continuous
  have hdf (j : ℕ) : MemLp (gradS (F j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous
  have hdg (j : ℕ) : MemLp (gradS (G j)) 2 μ :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hG j)).continuous
  have hBm : ∀ᵐ x ∂μ, |u x| ≤ B := huM.mono fun _ hx ↦ hx.trans hB
  have hCn : ∀ᵐ x ∂μ, |v x| ≤ C := hvN.mono fun _ hx ↦ hx.trans hC
  have hFm' : Tendsto (fun j ↦ ∫ x, ‖F j x-u x‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hFm
  have hGm' : Tendsto (fun j ↦ ∫ x, ‖G j x-v x‖^2 ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sq_abs] using hGm
  have hMass := strongLTwo_smul_convergence (fun j ↦ (hF j).continuous.aestronglyMeasurable)
    hu.1.aestronglyMeasurable (hM.trans hB) (fun j ↦ ae_of_all μ (hBF j)) hBm hFp hV hv.1 hGm'
  have hL := strongLTwo_smul_convergence (fun j ↦ (hG j).continuous.aestronglyMeasurable)
    hv.1.aestronglyMeasurable (hN.trans hC) (fun j ↦ ae_of_all μ (hCG j)) hCn hGp hdf hu.2.1 hFd
  have hR := strongLTwo_smul_convergence (fun j ↦ (hF j).continuous.aestronglyMeasurable)
    hu.1.aestronglyMeasurable (hM.trans hB) (fun j ↦ ae_of_all μ (hBF j)) hBm hFp hdg hv.2.1 hGd
  have hL₀ := memLp_round_bdd_smul hv.1.aestronglyMeasurable hu.2.1 hvN
  have hR₀ := memLp_round_bdd_smul hu.1.aestronglyMeasurable hv.2.1 huM
  have hDL (j : ℕ) := memLp_round_bdd_smul (hG j).continuous.aestronglyMeasurable (hdf j) (ae_of_all μ (hCG j))
  have hDR (j : ℕ) := memLp_round_bdd_smul (hF j).continuous.aestronglyMeasurable (hdg j) (ae_of_all μ (hBF j))
  refine ⟨memLp_round_bdd_smul hu.1.aestronglyMeasurable hv.1 huM,hL₀.add hR₀,f,hf,?_,?_⟩
  · simpa only [f,Real.norm_eq_abs,sq_abs,smul_eq_mul,Pi.mul_apply] using hMass
  · have hUp := (hL.add hR).const_mul 2
    simp only [zero_add,mul_zero] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) (fun j ↦ ?_)
    have hLI : Integrable (fun x ↦ ‖G j x • gradS (F j) x-v x • du x‖^2) μ :=
      ((hDL j).sub hL₀).integrable_norm_pow (by norm_num)
    have hRI : Integrable (fun x ↦ ‖F j x • gradS (G j) x-u x • dv x‖^2) μ :=
      ((hDR j).sub hR₀).integrable_norm_pow (by norm_num)
    rw [← integral_add hLI hRI,← integral_const_mul]
    have hFj : MemLp (gradS (f j)) 2 μ :=
      memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
    apply integral_mono (((hFj.sub (hL₀.add hR₀)).integrable_norm_pow (by norm_num)))
      ((hLI.add hRI).const_mul _)
    intro x
    let a := G j x • gradS (F j) x-v x • du x
    let d := F j x • gradS (G j) x-u x • dv x
    have hEq : gradS (f j) x - (v x • du x+u x • dv x) = a+d := by
      rw [gradS_product_apply (hF j) (hG j)]
      unfold a d
      abel
    change ‖gradS (f j) x - (v x • du x+u x • dv x)‖^2 ≤ 2*(‖a‖^2+‖d‖^2)
    rw [hEq,norm_add_sq_real]
    have hn := sq_nonneg ‖a-d‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn]

end YauGap.Geometry
