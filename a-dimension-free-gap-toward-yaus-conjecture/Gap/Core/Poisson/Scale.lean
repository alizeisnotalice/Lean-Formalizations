module
public import Gap.Core.Poisson.Bound

/-! # Round Laplacian and normalized average under the exact physical dilation -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Poisson
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Hodge YauGap.Limit
open YauGap.Moving YauGap.Endpoint YauGap.Entropy
variable {n : ℕ}

theorem average_dilation {g : Amb n → ℝ} (hg : Continuous g) :
    roundAverage n (unitPhysicalCoefficient n g hg) = ∫ x, g x ∂round n := by
  have hd : Continuous (fun x : Amb n => g (Real.sqrt n • x)) :=
    hg.comp ((Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).continuous)
  change roundAverage n (roundRestrict _ hd) = _
  rw [roundAverage_apply,integral_roundRestrict,integral_round n g hg,div_eq_inv_mul,
    measureReal_def,measureReal_def,roundVolume_univ]

theorem rescale (hn : 0 < n) (f : SmoothSphereTests n) (z : RoundSphere n) :
    physicalSmoothTest n f (radial n z) = smoothUnitRestrict n f z := by
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  unfold radial physicalSmoothTest
  rw [inv_smul_smul₀ hr]
  rfl

theorem rescale_lap (hn : 0 < n) (f : SmoothSphereTests n) (z : RoundSphere n) :
    roundLaplaceLinear n f z = n * lapS (physicalSmoothTest n f) (radial n z) := by
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have he : (fun y => physicalSmoothTest n f (Real.sqrt n • y)) = f.val := by
    funext y
    simp only [physicalSmoothTest, inv_smul_smul₀ hr]
  have hl := unitLap_dilation hn (smooth_physicalSmoothTest n f)
    (show ‖z.val‖ = 1 by simp)
  rw [he,unitDivergence_eq_sphereDivergence,unitGrad_eq_roundGradient] at hl
  exact hl

theorem radial_surj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ z : RoundSphere n, radial n z = x := by
  refine ⟨roundUnitPoint hn x,?_⟩
  rw [radial,roundUnitPoint_on_sphere hn hx,smul_inv_smul₀
    (Real.sqrt_pos.mpr (show (0:ℝ) < n by exact_mod_cast hn)).ne']

theorem average_restrict (hn : 0 < n) (f : SmoothSphereTests n) :
    roundAverage n (smoothUnitRestrict n f) = ∫ x, physicalSmoothTest n f x ∂round n := by
  rw [← average_dilation (smooth_physicalSmoothTest n f).continuous]
  exact congrArg _ (ContinuousMap.ext fun z => (rescale hn f z).symm)

theorem norm_center (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SmoothSphereTests n,
      ‖centerRoundMap n (smoothUnitRestrict n f)‖ ≤ D * ‖roundLaplaceLinear n f‖ := by
  obtain ⟨a,ha,hK⟩ := heat_floor hn
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro f
  let u := physicalSmoothTest n f
  let C := ‖centerRoundMap n (smoothUnitRestrict n f)‖
  let L := ‖roundLaplaceLinear n f‖
  let m := ∫ z, u z ∂round n
  have hu := smooth_physicalSmoothTest n f
  have hc (z : RoundSphere n) : centerRoundMap n (smoothUnitRestrict n f) z = u (radial n z) - m := by
    rw [centerRoundMap_apply,average_restrict hn,← rescale hn]
  have hb (x) (hx : x ∈ shell n) : |u x - m| ≤ C := by
    obtain ⟨z,rfl⟩ := radial_surj hn hx
    rw [← hc,← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  have hl (x) (hx : x ∈ shell n) : |lapS u x| ≤ L := by
    obtain ⟨z,rfl⟩ := radial_surj hn hx
    have hL := (roundLaplaceLinear n f).norm_coe_le_norm z
    rw [Real.norm_eq_abs,rescale_lap hn,abs_mul,Nat.abs_cast] at hL
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans hL
  have hM : C ≤ (1-a)*C + L := by
    have he (z : RoundSphere n) :
        ‖centerRoundMap n (smoothUnitRestrict n f) z‖ ≤ (1-a)*C + L := by
      have hp := heat_centered hn hu.continuous (norm_radial z) (hK _ (norm_radial z)) hb
      have hd := heat_laplace_error hn hu (norm_radial z) hl
      rw [Real.norm_eq_abs,hc]
      exact (abs_sub_le _ (heatApply (kernel n) 1 u (radial n z)) _).trans
        (by rw [add_comm,abs_sub_comm (u _)]; exact add_le_add hp hd)
    exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans (he (unitBasePoint n)))).mpr he
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  change C*a ≤ L
  linarith only [hM]

end YauGap.Poisson
