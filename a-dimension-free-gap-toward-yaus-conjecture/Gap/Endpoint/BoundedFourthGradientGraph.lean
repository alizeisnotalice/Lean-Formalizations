module

public import Gap.Endpoint.RoundFourthGradient
public import Gap.Endpoint.BoundedHeatGraphApproximation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace Limit
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ}

theorem lp_norm_fourth_eq_of_ae {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} (u : Lp V 4 μ) (f : Ω → V) (h : u =ᵐ[μ] f) :
    ‖u‖^4 = ∫ x,‖f x‖^4 ∂μ := by
  have he : ‖u‖ = lpNorm f 4 μ := by
    rw [Lp.norm_def,eLpNorm_congr_ae h,toReal_eLpNorm]
  rw [he,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
    ((Lp.aestronglyMeasurable u).congr h)]
  let M := ∫ x,‖f x‖^4 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [show (4:ℝ≥0∞).toReal = 4 by norm_num]
  simp only [show ∀ x : ℝ, x^(4:ℝ) = x^(4:ℕ) from fun x => Real.rpow_natCast x 4]
  change (M^((4:ℝ)⁻¹))^4 = M
  rw [← Real.rpow_natCast,← Real.rpow_mul hM]
  norm_num

set_option maxHeartbeats 1000000 in
/-- A uniformly bounded sequence of smooth round tests converging in
the physical H² graph also converges in the L⁴ gradient norm. -/
theorem bounded_round_graph_gradient_L4 (hn : 0 < n)
    (z : RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (f : ℕ → Amb n → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hb : ∀ j x, ‖x‖ = Real.sqrt n → |f j x| ≤ B)
    (hz : Tendsto (fun j => smoothRoundH2 (round n) (round_support n) (f j) (hf j)) atTop (𝓝 z)) :
    ∃ _hd : MemLp (roundH2Gradient z : Amb n → Amb n) 4 (round n),
      Tendsto (fun j => ∫ x,‖gradS (f j) x-roundH2Gradient z x‖^4 ∂round n) atTop (𝓝 0) := by
  let μ := round n
  let F (j : ℕ) : SmoothSphereTests n := ⟨f j,hf j⟩
  let U (j : ℕ) := smoothRoundH2 μ (round_support n) (f j) (hf j)
  let H := roundContinuousFiber (fun _ : Amb n => tensorCoordinatesCLM n) continuous_const
  let DG := H.comp (roundH2Hess (τ := μ) (hτ := round_support n))
  let D := roundH2D n
  let G := roundH2Gradient (n := n)
  let _ : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let k4 (j : ℕ) : MemLp (gradS (f j)) 4 μ := by
    have hs := (contDiff_gradS (hf j)).continuous
    obtain ⟨K,hK⟩ := norm_ae_bounded_round (round_support n) hs.continuousOn
    exact MemLp.of_bound hs.aestronglyMeasurable K hK
  let g4 (j : ℕ) := (k4 j).toLp (gradS (f j))
  have hDiff (i j : ℕ) : smoothRoundH2 μ (round_support n) (f i-f j) ((hf i).sub (hf j)) = U i-U j := by
    apply Subtype.ext
    change smoothRoundJetLinear (round_support n) (F i-F j) = _
    exact map_sub _ _ _
  have hGrad (i j : ℕ) : gradS (f i-f j)=gradS (f i)-gradS (f j) := by
    have hu : ContDiff ℝ ∞ ((-1:ℝ) • f j) := by
      change ContDiff ℝ ∞ (fun y => (-1:ℝ) • f j y)
      exact (hf j).const_smul (-1)
    rw [show f i-f j=f i+(-1:ℝ) • f j by ext x; simp [sub_eq_add_neg],
      Moving.gradS_add (hf i) hu,Moving.gradS_smul (-1) (hf j)]
    simp [sub_eq_add_neg]
  have hCosts (i j : ℕ) : ‖g4 i-g4 j‖^4 ≤
      8*B^2*(‖D (U i)-D (U j)‖^2+4*‖DG (U i)-DG (U j)‖^2) := by
    have ha := round_gradient_fourth_budget hn ((hf i).sub (hf j)) (by positivity : 0 ≤ B+B)
      (fun x hx => (abs_sub _ _).trans (add_le_add (hb i x hx) (hb j x hx)))
    have hG4 : g4 i-g4 j =ᵐ[μ] gradS (f i-f j) := by
      filter_upwards [Lp.coeFn_sub (g4 i) (g4 j),(k4 i).coeFn_toLp,(k4 j).coeFn_toLp] with x h0 hi hj
      rw [h0,Pi.sub_apply,hi,hj,hGrad,Pi.sub_apply]
    have hD : D (U i)-D (U j) =ᵐ[μ] (fun x => -lapS (f i-f j) x) := by
      rw [← map_sub,← hDiff]
      exact roundH2D_smooth_ae ((hf i).sub (hf j))
    have hH : DG (U i)-DG (U j) =ᵐ[μ] fun x => Geometry.tensorCoordinates (hessS (f i-f j) x) := by
      rw [← map_sub,← hDiff]
      let J := smoothRoundH2 μ (round_support n) (f i-f j) ((hf i).sub (hf j))
      filter_upwards [roundContinuousFiber_ae (fun _ : Amb n => tensorCoordinatesCLM n)
        continuous_const (roundH2Hess J),roundH2Hess_smooth_ae (τ := μ)
          (hτ := round_support n) ((hf i).sub (hf j))] with x h1 h2
      change H (roundH2Hess J) x = _
      rw [h1,show roundH2Hess J x = hessS (f i-f j) x from h2]
      rfl
    have hD' := lp_norm_sq_eq_of_ae _ _ hD
    simp only [norm_neg,Real.norm_eq_abs,sq_abs] at hD'
    have hH' := lp_norm_sq_eq_of_ae _ _ hH
    have hI₁ : Integrable (fun x => (lapS (f i-f j) x)^2) μ :=
      (isotropic_round_stress hn).integrable ((Geometry.contDiff_lapS ((hf i).sub (hf j))).continuous.pow 2)
    have hI₂ : Integrable (fun x => hsSq (hessS (f i-f j) x)) μ :=
      (isotropic_round_stress hn).integrable
        (((tensorCoordinatesCLM n).continuous.comp (contDiff_roundHess ((hf i).sub (hf j))).continuous).norm.pow 2)
    change ‖DG (U i)-DG (U j)‖^2 = ∫ x,hsSq (hessS (f i-f j) x) ∂μ at hH'
    rw [lp_norm_fourth_eq_of_ae _ _ hG4]
    have hh := integral_add hI₁ (hI₂.const_mul 4)
    change (∫ x,(lapS (f i-f j) x)^2+4*hsSq (hessS (f i-f j) x) ∂μ) = _ at hh
    change (∫ x,‖gradS (f i-f j) x‖^4 ∂μ) ≤
      2*(B+B)^2*(∫ x,(lapS (f i-f j) x)^2+4*hsSq (hessS (f i-f j) x) ∂μ) at ha
    rw [hh,integral_const_mul,← hD',← hH'] at ha
    convert ha using 1; ring
  have hDL : Tendsto (fun j => D (U j)) atTop (𝓝 (D z)) := (D.continuous.tendsto z).comp hz
  have hHL : Tendsto (fun j => DG (U j)) atTop (𝓝 (DG z)) := (DG.continuous.tendsto z).comp hz
  have hC : CauchySeq g4 := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let d := ε^4/(40*B^2+1)
    have hd : 0 < d := div_pos (pow_pos hε _) (by positivity)
    obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp (hDL.cauchySeq) (Real.sqrt d) (Real.sqrt_pos_of_pos hd)
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp (hHL.cauchySeq) (Real.sqrt d) (Real.sqrt_pos_of_pos hd)
    refine ⟨max J K,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hD₂ := pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [dist_eq_norm] using (hJ i ((le_max_left J K).trans hi) j
        ((le_max_left J K).trans hj)).le) 2
    have hH₂ := pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [dist_eq_norm] using (hK i ((le_max_right J K).trans hi) j
        ((le_max_right J K).trans hj)).le) 2
    rw [Real.sq_sqrt hd.le] at hD₂ hH₂
    have he : 40*B^2*d < ε^4 := by
      unfold d
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 40*B^2+1)]
      nlinarith only [pow_pos hε 4]
    have hLead := mul_le_mul_of_nonneg_left (add_le_add hD₂
      (mul_le_mul_of_nonneg_left hH₂ (by norm_num : (0:ℝ) ≤ 4))) (by positivity : 0 ≤ 8*B^2)
    apply lt_of_pow_lt_pow_left₀ 4 hε.le
    exact (hCosts i j).trans_lt (hLead.trans_lt (by convert he using 1; ring))
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hC
  let hq₂ := (Lp.memLp q).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  let q₂ := hq₂.toLp q
  let g₂ j := G (U j)
  have hRep (j : ℕ) : g₂ j =ᵐ[μ] gradS (f j) :=
    (memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous).coeFn_toLp
  have hNorm (j : ℕ) : ‖g₂ j-q₂‖ ≤ ‖g4 j-q‖ := by
    have ha : g₂ j-q₂ =ᵐ[μ] (g4 j-q : Lp (Amb n) 4 μ) := by
      filter_upwards [Lp.coeFn_sub (g₂ j) q₂,Lp.coeFn_sub (g4 j) q,hRep j,
        (k4 j).coeFn_toLp,hq₂.coeFn_toLp] with x hx hy h1 h2 h3
      rw [hx,hy,Pi.sub_apply,Pi.sub_apply,h1,h2,h3]
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae ha]
    exact ENNReal.toReal_mono (Lp.memLp (g4 j-q)).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 4))
  have hG : Tendsto g₂ atTop (𝓝 q₂) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hNorm (tendsto_iff_norm_sub_tendsto_zero.mp hq)
  have hEq : G z = q₂ := tendsto_nhds_unique ((G.continuous.tendsto z).comp hz) hG
  have hEq' : (G z : Amb n → Amb n) =ᵐ[μ] q := by rw [hEq]; exact hq₂.coeFn_toLp
  refine ⟨(memLp_congr_ae hEq').mpr (Lp.memLp q),?_⟩
  have hLimit := (tendsto_iff_norm_sub_tendsto_zero.mp hq).pow 4
  rw [zero_pow (by decide : (4:ℕ) ≠ 0)] at hLimit
  apply hLimit.congr
  intro j
  apply lp_norm_fourth_eq_of_ae
  filter_upwards [Lp.coeFn_sub (g4 j) q,(k4 j).coeFn_toLp,hEq'] with x hx hy hq'
  rw [hx,Pi.sub_apply,hy,hq']

end YauGap.Endpoint
