module

public import Gap.Moving.RoundGraphEstimate
public import Gap.Moving.RoundLoad
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology NNReal

namespace YauGap.Moving

open YauGap.Hodge YauGap.Limit

variable {n : ℕ}

def shiftedRoundLoad (a b : ℝ) : RoundDomain n →L[ℝ] Lp ℝ 2 (round n) :=
  a • roundH2Value + b • roundH2D n

/-- Quantitative lower bound on the whole physical round graph. -/
theorem roundLowerBound (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : RoundDomain n) :
    ‖u‖ ≤ max a⁻¹ b⁻¹ * ‖shiftedRoundLoad a b u‖ := by
  let v := roundH2Value u
  let w := roundH2D n u
  have hsq := norm_add_sq_real (a • v) (b • w)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha,
    abs_of_pos hb, real_inner_smul_left, real_inner_smul_right] at hsq
  have hcross : 0 ≤ a * (b * ⟪v, w⟫_ℝ) :=
    mul_nonneg ha.le (mul_nonneg hb.le (roundH2D_pair_nonneg hn u))
  have hv : a * ‖v‖ ≤ ‖shiftedRoundLoad a b u‖ := by
    apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).mp
    change (a * ‖v‖)^2 ≤ ‖a • v + b • w‖^2
    linarith only [hsq, hcross, sq_nonneg (b * ‖w‖)]
  have hw : b * ‖w‖ ≤ ‖shiftedRoundLoad a b u‖ := by
    apply (sq_le_sq₀ (mul_nonneg hb.le (norm_nonneg _)) (norm_nonneg _)).mp
    change (b * ‖w‖)^2 ≤ ‖a • v + b • w‖^2
    linarith only [hsq, hcross, sq_nonneg (a * ‖v‖)]
  have hv' : ‖v‖ ≤ max a⁻¹ b⁻¹ * ‖shiftedRoundLoad a b u‖ := by
    have h := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hv)
    rw [div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hw' : ‖w‖ ≤ max a⁻¹ b⁻¹ * ‖shiftedRoundLoad a b u‖ := by
    have h := (le_div_iff₀ hb).mpr (by simpa [mul_comm] using hw)
    rw [div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hjet := physical_jet_components_le hn u
  change max ‖v‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) ≤ _
  exact max_le hv' (max_le (hjet.1.trans hw') (hjet.2.trans hw'))

theorem shiftedRoundLoad_smooth_ae (a b : ℝ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    shiftedRoundLoad a b (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[round n]
      fun x => a * f x - b * lapS f x := by
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let v := roundH2Value u
  let w := roundH2D n u
  have hv : v =ᵐ[round n] f := (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  have hw := roundH2D_smooth_ae hf
  change (a • v + b • w : Lp ℝ 2 (round n)) =ᵐ[round n] _
  filter_upwards [hv, hw, Lp.coeFn_add (a • v) (b • w), Lp.coeFn_smul a v, Lp.coeFn_smul b w]
    with x hvx hwx hsum hav hbw
  rw [hsum]
  change (a • v) x + (b • w) x = _
  rw [hav, hbw]
  change a * v x + b * w x = _
  rw [hvx, show w x = -lapS f x from hwx]
  ring

set_option maxHeartbeats 500000 in
/-- Density of the shifted round operator range in physical L². -/
theorem denseRange_shiftedRoundLoad (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    DenseRange (shiftedRoundLoad (n := n) a b) := by
  let m := round n
  let r := Real.sqrt n
  let emb := BoundedContinuousFunction.toLp 2 m ℝ (E := ℝ)
  have rpos : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hDense : DenseRange emb :=
    BoundedContinuousFunction.toLp_denseRange (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := m)
      ENNReal.ofNat_ne_top
  intro target
  apply closure_minimal _ isClosed_closure (hDense target)
  rintro _ ⟨g, rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro η hη
  let G : C(RoundSphere n, ℝ) :=
    ⟨fun x => g (r • x.val), g.continuous.comp
      ((r • ContinuousLinearMap.id ℝ (Amb n)).continuous.comp continuous_subtypeVal)⟩
  obtain ⟨q, ⟨f, rfl⟩, hnear⟩ := Metric.mem_closure_iff.mp
    (denseRange_shiftedUnitLoad (n := n) ha (div_nonneg hb (Nat.cast_nonneg n)) G)
    (η / 2) (by linarith)
  let F : Amb n → ℝ := fun x => f.val (r⁻¹ • x)
  have hF : ContDiff ℝ ∞ F := (SmoothSphereTests.smooth f).comp
    (r⁻¹ • ContinuousLinearMap.id ℝ (Amb n)).contDiff
  have hF_dilate : (fun x => F (r • x)) = f.val := by
    funext x
    simp only [F, inv_smul_smul₀ rpos.ne']
  let u := smoothRoundH2 m (round_support n) F hF
  let z := shiftedRoundLoad a b u
  refine ⟨z, ⟨u, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hz := shiftedRoundLoad_smooth_ae a b hF
  have hconst := (memLp_const (μ := m) (p := 2) (η / 2)).coeFn_toLp
  have hg := BoundedContinuousFunction.coeFn_toLp 2 m ℝ g
  have hnorm : ‖z - emb g‖ ≤ ‖Lp.const 2 m (η / 2)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub z (emb g), hz, hg, hconst, round_support n]
      with x hsub hx hgx hcx hrad
    let y : Amb n := r⁻¹ • x
    have hyn : ‖y‖ = 1 := by
      rw [show y = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rpos),
        hrad, inv_mul_cancel₀ rpos.ne']
    let y₁ : RoundSphere n := ⟨y, by simpa using hyn⟩
    have hxy : r • y = x := smul_inv_smul₀ rpos.ne' x
    have hLap : roundLaplacian f.val y = (n : ℝ) * lapS F x := by
      have he := unitLap_dilation hn hF hyn
      change unitDivergence (unitGrad (fun x => F (r • x))) y = (n : ℝ) * lapS F (r • y) at he
      rw [hF_dilate, unitGrad_eq_roundGradient, unitDivergence_eq_sphereDivergence, hxy] at he
      exact he
    have hV : F x = f.val y := rfl
    have hval : z x = shiftedUnitLoad a (b / (n : ℝ)) f y₁ := by
      rw [show z x = a * F x - b * lapS F x from hx, shiftedUnitLoad_apply, hV]
      change _ = a * f.val y - (b / (n : ℝ)) * roundLaplacian f.val y
      rw [hLap]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hG : G y₁ = g x := by change g (r • y) = g x; rw [hxy]
    change ‖(z - emb g) x‖ ≤ ‖((memLp_const (μ := m) (p := 2) (η / 2)).toLp _) x‖
    rw [hsub, hcx]
    change ‖z x - emb g x‖ ≤ ‖η / 2‖
    rw [hval, show emb g x = g x from hgx, ← hG]
    have hpoint := (shiftedUnitLoad a (b / (n : ℝ)) f - G).norm_coe_le_norm y₁
    have hnear' : ‖shiftedUnitLoad a (b / (n : ℝ)) f - G‖ < η / 2 := by
      rwa [dist_eq_norm, norm_sub_rev] at hnear
    exact hpoint.trans (hnear'.le.trans (le_abs_self _))
  have hmass : m.real univ = 1 := by simp [m, Measure.real]
  have hconstNorm : ‖Lp.const 2 m (η / 2)‖ = η / 2 := by
    rw [Lp.norm_const' (p := 2) (μ := m) (c := η / 2) (by norm_num) ENNReal.ofNat_ne_top,
      hmass, Real.one_rpow, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact hnorm.trans_lt (by rw [hconstNorm]; linarith)

/-- The actual positive shifted Laplacian is bijective from the round H²
graph onto round (L^2), for all positive constants. -/
theorem bijective_shiftedRoundLoad (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.Bijective (shiftedRoundLoad (n := n) a b) := by
  let T := shiftedRoundLoad (n := n) a b
  let C : ℝ≥0 := ⟨max a⁻¹ b⁻¹, (inv_nonneg.mpr ha.le).trans (le_max_left _ _)⟩
  have hanti : AntilipschitzWith C T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact roundLowerBound hn ha hb (u - v)
  refine ⟨hanti.injective, fun y => ?_⟩
  have hclosed := hanti.isClosed_range T.uniformContinuous
  have hd := denseRange_shiftedRoundLoad hn ha hb.le y
  rwa [hclosed.closure_eq] at hd

end YauGap.Moving
