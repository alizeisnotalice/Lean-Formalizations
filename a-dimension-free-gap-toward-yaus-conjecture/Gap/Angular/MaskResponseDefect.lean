module

public import Gap.Angular.ActualDyadicMarkovMass

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def physicalDefectSeminorm (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] : Seminorm ℝ (RoundDomain n) :=
  quadraticSeminorm ((ContinuousLinearMap.coeLM ℝ).comp (physicalGraphDefect p h).toLinearMap)
    (physicalGraph_defect_symm hn p h) (physicalGraph_defect_nonneg hn p h)

theorem physicalDefectSeminorm_apply (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    (z : RoundDomain n) :
    physicalDefectSeminorm hn p h z = Real.sqrt (physicalGraphDefect p h z z) := rfl

theorem physicalDefectSeminorm_square (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    (z : RoundDomain n) :
    (physicalDefectSeminorm hn p h z)^2 = physicalGraphDefect p h z z :=
  Real.sq_sqrt (physicalGraph_defect_nonneg hn p h z)

theorem physicalGraphDefect_eq_centered (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (z : RoundDomain n) :
    physicalGraphDefect p h z z = physicalGraphEnergy p h z - ‖weightedCenteredValue p z‖^2 / 2 := by
  rw [physicalGraphDefect_apply,real_inner_self_eq_norm_sq]
  change physicalGraphEnergy p h z - (1/2)*‖weightedCenteredValue p z‖^2 = _
  ring

theorem physicalDefectSeminorm_contractions (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s : ℝ} (hs : 0 < s) (z : RoundDomain n) :
    let P := graphPhysicalP hn p h.1.continuous hs
    let N := physicalDefectSeminorm hn p h
    N (P z) ≤ N z ∧ N (z-P z) ≤ N z := by
  let P := graphPhysicalP hn p h.1.continuous hs
  have hb := (weighted_graph_three_contractions hn h p hs z).2.2
  change (physicalGraphEnergy p h (P z) - ‖weightedCenteredValue p (P z)‖^2/2 ≤
    physicalGraphEnergy p h z - ‖weightedCenteredValue p z‖^2/2) ∧
    (physicalGraphEnergy p h (z-P z) - ‖weightedCenteredValue p (z-P z)‖^2/2 ≤
    physicalGraphEnergy p h z - ‖weightedCenteredValue p z‖^2/2) at hb
  simp only [← physicalGraphDefect_eq_centered p h] at hb
  exact ⟨Real.sqrt_le_sqrt hb.1,Real.sqrt_le_sqrt hb.2⟩

theorem graphPhysicalP_gradient_contract (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    let P := graphPhysicalP hn p h.1.continuous hs
    let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
    ‖G (P u)‖ ≤ ‖G u‖ := by
  let P := graphPhysicalP hn p h.1.continuous hs
  let v := P u
  let w := u-v
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  have he : ⟪V w,X v⟫_ℝ = s*⟪G w,G v⟫_ℝ := weighted_graph_green hn h p s w v
  have hX : X v = V w := by
    change X (P u) = V (u-P u)
    rw [weightedGraphPhysicalP_X,map_sub]
  have hp : 0 ≤ ⟪G v,G w⟫_ℝ := by
    rw [← hX,real_inner_self_eq_norm_sq] at he
    have hh : 0 ≤ ⟪G w,G v⟫_ℝ := nonneg_of_mul_nonneg_right (he ▸ sq_nonneg ‖X v‖) hs
    exact hh.trans_eq (real_inner_comm _ _)
  change ‖G v‖ ≤ ‖G u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu : u = v+w := by dsimp only [w]; abel
  rw [hu,map_add,norm_add_sq_real]
  linarith only [hp,sq_nonneg ‖G w‖]

theorem weightedCenteredValue_normSq_le (p : RoundDensityBounds ρ)
    [IsProbabilityMeasure (weighted ρ)] (z : RoundDomain n) :
    ‖weightedCenteredValue p z‖^2 ≤ ‖weightedH2Value p z‖^2 := by
  let u := weightedH2Value p z
  let e := lpOne (weighted ρ)
  let m := lpMean (weighted ρ) u
  have he : ‖e‖^2 = 1 := by
    rw [lp_norm_sq_eq_of_ae _ _ (lpOne_ae (weighted ρ))]
    simp [Measure.real]
  have hm : ⟪u,e⟫_ℝ = m := (real_inner_comm _ _).trans rfl
  rw [weightedCenteredValue_apply]
  change ‖u-m • e‖^2 ≤ ‖u‖^2
  rw [norm_sub_sq_real,norm_smul,mul_pow,he,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,hm]
  linarith only [sq_nonneg m]

theorem maskResponse_scaled_defect_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsProbabilityMeasure (weighted ρ)]
    {s : ℝ} (hs : 0 < s) (z : RoundDomain n) (l : ℤ) :
    let q := actualAmplitudeResponse hn p h.1.continuous hs z l
    (amplitudeScale l)^2 * physicalGraphDefect p h q q ≤ 64 * physicalGraphDefect p h z z := by
  let P := graphPhysicalP hn p h.1.continuous hs
  let N := physicalDefectSeminorm hn p h
  let q := actualAmplitudeResponse hn p h.1.continuous hs z l
  have hN := fun v ↦ physicalDefectSeminorm_contractions hn p h hs v
  have he : N (amplitudeScale l • q) ≤ 8 * N z :=
    maskResponse_scaled_budget N P.toLinearMap (fun v ↦ (hN v).1) (fun v ↦ (hN v).2) z l
  have hSq := pow_le_pow_left₀ (apply_nonneg N _) he 2
  rw [map_smul_eq_mul, Real.norm_of_nonneg (amplitudeScale_pos l).le,mul_pow,mul_pow,
    physicalDefectSeminorm_square,physicalDefectSeminorm_square] at hSq
  norm_num at hSq
  exact hSq

end YauGap.Selection
