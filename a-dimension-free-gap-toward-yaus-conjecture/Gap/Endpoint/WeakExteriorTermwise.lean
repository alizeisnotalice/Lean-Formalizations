module

public import Gap.Endpoint.ActualExteriorEnergyIdentity

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ e : Amb n → ℝ} {A : Amb n → End n} {de : Amb n → Amb n}

theorem weak_stress_energy_integrable (pair : SmoothPair ρ A)
    {d : Amb n → Amb n} (hd : MemLp d 2 (weighted ρ)) :
    Integrable (fun x => ⟪A x (d x),d x⟫_ℝ) (weighted ρ) := by
  let τ := weighted ρ
  have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA : AEStronglyMeasurable A τ := pair.2.1.continuous.aestronglyMeasurable
  refine (hd.integrable_norm_pow (p := 2) (by norm_num)).mono'
    ((hApply.comp_aestronglyMeasurable (hA.prodMk hd.aestronglyMeasurable)).inner
      hd.aestronglyMeasurable) ?_
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  change ‖⟪A x (d x),d x⟫_ℝ‖ ≤ ‖d x‖^2
  rw [Real.norm_of_nonneg (hx.2.2.1 _)]
  exact hx.2.2.2.1 _

theorem weak_stress_pair_abs_le (pair : SmoothPair ρ A)
    {d v : Amb n → Amb n} (hd : MemLp d 2 (weighted ρ)) (hv : MemLp v 2 (weighted ρ)) :
    2*|∫ x,⟪A x (d x),v x⟫_ℝ ∂weighted ρ| ≤
      (∫ x,⟪A x (d x),d x⟫_ℝ ∂weighted ρ)+
      ∫ x,⟪A x (v x),v x⟫_ℝ ∂weighted ρ := by
  let τ := weighted ρ
  let F x := ⟪A x (d x),v x⟫_ℝ
  have hApply : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA : AEStronglyMeasurable A τ := pair.2.1.continuous.aestronglyMeasurable
  have hMeas : AEStronglyMeasurable F τ :=
    (hApply.comp_aestronglyMeasurable (hA.prodMk hd.aestronglyMeasurable)).inner hv.aestronglyMeasurable
  have hF : Integrable F τ := (hd.norm.integrable_mul hv.norm).mono' hMeas (by
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    have hU := Smoothing.admissible_norm_le hx
    change |F x| ≤ ‖d x‖*‖v x‖
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (norm_nonneg (d x)))) (norm_nonneg _)))
  have hD := weak_stress_energy_integrable pair hd
  have hV := weak_stress_energy_integrable pair hv
  apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← integral_const_mul,← integral_add hD hV]
  refine integral_mono_ae (hF.abs.const_mul 2) (hD.add hV) ?_
  filter_upwards [pair.2.2.1.2.2.2.1] with x hx
  have hP := hx.2.2.1 (d x+v x)
  have hM := hx.2.2.1 (d x-v x)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at hP hM
  have hSymm : ⟪A x (v x),d x⟫_ℝ=⟪A x (d x),v x⟫_ℝ :=
    (hx.2.1 (v x) (d x)).trans (real_inner_comm _ _)
  rw [hSymm] at hP hM
  change 2*|F x| ≤ _
  rcases le_total 0 (F x) with hy|hy
  · rw [abs_of_nonneg hy]
    unfold F
    linarith only [hM]
  · rw [abs_of_nonpos hy]
    unfold F
    linarith only [hP]

private theorem norm_sub_sq_upper {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u-v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

private theorem bounded_difference_jet_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Amb n → ℝ} {U V : Lp E 2 (round n)} {B C : ℝ}
    (hf : AEStronglyMeasurable f (round n)) (hg : AEStronglyMeasurable g (round n))
    (hfb : ∀ᵐ x ∂round n, |f x| ≤ B) (hgb : ∀ᵐ x ∂round n, |g x| ≤ C) :
    (∫ x,‖f x • V x-g x • U x‖^2 ∂round n) ≤
      2*(∫ x,(f x)^2*‖V x‖^2+(g x)^2*‖U x‖^2 ∂round n) := by
  let μ := round n
  have hF := memLp_round_bdd_smul hf (Lp.memLp V) hfb
  have hG := memLp_round_bdd_smul hg (Lp.memLp U) hgb
  have hfi : Integrable (fun x => (f x)^2*‖V x‖^2) μ :=
    (hF.integrable_norm_pow (p := 2) (by norm_num)).congr (Eventually.of_forall fun x => by
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs])
  have hgi : Integrable (fun x => (g x)^2*‖U x‖^2) μ :=
    (hG.integrable_norm_pow (p := 2) (by norm_num)).congr (Eventually.of_forall fun x => by
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs])
  rw [← integral_const_mul]
  refine integral_mono ((hF.sub hG).integrable_norm_pow (p := 2) (by norm_num))
    ((hfi.add hgi).const_mul 2) (fun x => ?_)
  simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using norm_sub_sq_upper (f x • V x) (g x • U x)

set_option maxHeartbeats 850000 in
/-- The per-input P22 inequality with its original corrected tensors
and exact weak charge. Each fixed response term carries the square of
the other response, as required for the log-time summation. -/
theorem weak_exterior_termwise_cost (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (u v : RoundDomain n) {s B C : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (he : VolumeHOne e de)
    (hCharge : ∀ᵐ x ∂round n,
      s*(roundH2Value u x*roundH2D n v x-roundH2Value v x*roundH2D n u x)=ρ x*e x) :
    let zu := roundGraphCorrectedTensor A pair.2.1.continuous s u
    let zv := roundGraphCorrectedTensor A pair.2.1.continuous s v
    let nu := roundGraphNormalDefect A pair.2.1.continuous s u
    let nv := roundGraphNormalDefect A pair.2.1.continuous s v
    let f := roundH2Value u
    let g := roundH2Value v
    let df := roundH2Gradient u
    let dg := roundH2Gradient v
    let α x := f x • dg x-g x • df x
    s*(∫ x,‖wedgeComponents (df x) (dg x)‖^2 ∂round n) ≤
      (2/s)*((∫ x,(f x)^2*‖zv x‖^2+(g x)^2*‖zu x‖^2 ∂round n)+
        ∫ x,(f x)^2*‖nv x‖^2+(g x)^2*‖nu x‖^2 ∂round n)+
      2*s*(∫ x,(f x)^2*‖dg x‖^2+(g x)^2*‖df x‖^2 ∂round n)+
      (∫ x,⟪A x (de x),de x⟫_ℝ ∂weighted ρ)+∫ x,⟪A x (α x),α x⟫_ℝ ∂weighted ρ := by
  let μ := round n
  let τ := weighted ρ
  let zu := roundGraphCorrectedTensor A pair.2.1.continuous s u
  let zv := roundGraphCorrectedTensor A pair.2.1.continuous s v
  let nu := roundGraphNormalDefect A pair.2.1.continuous s u
  let nv := roundGraphNormalDefect A pair.2.1.continuous s v
  let f := roundH2Value u
  let g := roundH2Value v
  let df := roundH2Gradient u
  let dg := roundH2Gradient v
  let α x := f x • dg x-g x • df x
  have hEq := actual_weak_exterior_energy_identity hn pair u v hs hB hC hu hv he hCharge
  have hf : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable _
  have hg : AEStronglyMeasurable g μ := Lp.aestronglyMeasurable _
  have hZ := bounded_difference_jet_cost (U := zu) (V := zv) hf hg hu hv
  have hN := bounded_difference_jet_cost (U := nu) (V := nv) hf hg hu hv
  have hA := bounded_difference_jet_cost (U := df) (V := dg) hf hg hu hv
  have hAlpha : MemLp α 2 μ := (memLp_round_bdd_smul hf (Lp.memLp dg) hu).sub
    (memLp_round_bdd_smul hg (Lp.memLp df) hv)
  have hde := he.2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hAlpha' := hAlpha.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hCross := weak_stress_pair_abs_le pair hde hAlpha'
  have hNeg : -(∫ x,⟪A x (de x),α x⟫_ℝ ∂τ) ≤ |∫ x,⟪A x (de x),α x⟫_ℝ ∂τ| :=
    neg_le_abs _
  have hsA := mul_le_mul_of_nonneg_left hA (sq_nonneg s)
  have hsCross := mul_le_mul_of_nonneg_left hCross hs.le
  have hsNeg := mul_le_mul_of_nonneg_left hNeg (show 0 ≤ 2*s by positivity)
  change s^2*(∫ x,‖wedgeComponents (df x) (dg x)‖^2 ∂μ) =
    (∫ x,‖f x • zv x-g x • zu x‖^2 ∂μ)+(∫ x,‖f x • nv x-g x • nu x‖^2 ∂μ)+
    s^2*(∫ x,‖α x‖^2 ∂μ)-2*s*(∫ x,⟪A x (de x),α x⟫_ℝ ∂τ) at hEq
  apply le_of_mul_le_mul_left _ hs
  have hInv : s*(2/s)=2 := by field_simp [hs.ne']
  rw [mul_add,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,hInv]
  nlinarith only [hEq,hZ,hN,hsA,hsCross,hsNeg]

end YauGap.Endpoint
