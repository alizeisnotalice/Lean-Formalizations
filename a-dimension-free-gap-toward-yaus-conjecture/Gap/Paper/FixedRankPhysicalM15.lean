module
public import Gap.Paper.FixedRankIntrinsicRescale
public import Gap.Paper.FixedRankPhysicalSource
public import Gap.Paper.FixedRankSubintervalM15

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry YauGap.Moving
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
variable {n rank : ℕ}

/-- Receiver of all the genuine full, shortened and endpoint M15 estimates:
the physical intrinsic metric and actual weak covariant gradient are obtained
from the rotation jets with no norm increase. The actual weak time integral
is preserved, not just its norm. -/
theorem fixedRankPhysicalM15_readout (hn : 0 < n) {h T : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hT : T ≤ 1)
    (U : (r : ℝ) → fixedRankSobolevSpace n rank (h*Real.exp r))
    (hXm : @Measurable ℝ (fixedRankSobolevSpace n rank 1) _ (borel _)
      (fun r => fixedRankRescale n rank (mul_pos hh (Real.exp_pos r)) (U r)))
    (J : fixedRankSobolevSpace n rank 1) (K : ℝ)
    (hIU : Integrable (fun r => ‖U r‖^2) (volume.restrict {r | Real.exp r ≤ T}))
    (hE : (∫ r, ‖U r‖^2 ∂volume.restrict {r | Real.exp r ≤ T}) + ‖J‖^2 ≤ K)
    (hPair : ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
      Integrable (fun r => ⟪(fixedRankRescale n rank (mul_pos hh (Real.exp_pos r)) (U r)).val,W⟫_ℝ)
        (volume.restrict {r | Real.exp r ≤ T}) ∧
      ⟪J.val,W⟫_ℝ = ∫ r, ⟪(fixedRankRescale n rank (mul_pos hh (Real.exp_pos r)) (U r)).val,W⟫_ℝ
        ∂volume.restrict {r | Real.exp r ≤ T}) :
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let V r := fixedRankIntrinsicReadout n rank hn (h*Real.exp r) (U r)
    let J₀ := fixedRankIntrinsicReadout n rank hn 1 J
    Integrable (fun r => ‖V r‖^2) τ ∧
    (∫ r, ‖V r‖^2 ∂τ)+‖J₀‖^2 ≤ K ∧
    ∀ W : Lp (FixedRankCovJet n rank) 2 (round n),
      Integrable (fun r => ⟪(fixedRankIntrinsicReadout n rank hn 1
        (fixedRankRescale n rank (mul_pos hh (Real.exp_pos r)) (U r))).val,W⟫_ℝ) τ ∧
      ⟪J₀.val,W⟫_ℝ = ∫ r, ⟪(fixedRankIntrinsicReadout n rank hn 1
        (fixedRankRescale n rank (mul_pos hh (Real.exp_pos r)) (U r))).val,W⟫_ℝ ∂τ := by
  intro τ V J₀
  let A := fixedRankSobolevSpace n rank 1
  let P := Lp (FixedRankCovJet n rank) 2 (round n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : SecondCountableTopology P := roundLp_two_secondCountable n (FixedRankCovJet n rank)
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let R : A →L[ℝ] P := (fixedRankIntrinsicSpace n rank hn 1).subtypeL.comp
    (fixedRankIntrinsicReadout n rank hn 1)
  let L r := h*Real.exp r
  have hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos r)
  let X r := fixedRankRescale n rank (hL r) (U r)
  have hX : Measurable X := hXm
  have h₁ (r : ℝ) (hr : Real.exp r ≤ T) : L r ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_nonneg _) hh₁).trans (hr.trans hT)
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T :=
    ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hLm : Measurable L := measurable_const.mul Real.measurable_exp
  have hVM : Measurable (fun r => scaleFirstSquare (Real.sqrt (L r)⁻¹) (R (X r))) :=
    scaleFirstSquare_measurable (Real.continuous_sqrt.measurable.comp hLm.inv)
      (R.continuous.measurable.comp hX)
  have hEq : (fun r => ‖V r‖^2) =ᵐ[τ]
      (fun r => ‖scaleFirstSquare (Real.sqrt (L r)⁻¹) (R (X r))‖^2) := hAE.mono (fun r hr => by
    change ‖(fixedRankIntrinsicReadout n rank hn (L r) (U r)).val‖^2 =
      ‖scaleFirstSquare (Real.sqrt (L r)⁻¹)
        (fixedRankIntrinsicReadout n rank hn 1 (fixedRankRescale n rank (hL r) (U r))).val‖^2
    rw [fixedRankIntrinsicReadout_rescale hn (hL r) (h₁ r hr) (U r)]
    )
  have hMV : AEStronglyMeasurable (fun r => ‖V r‖^2) τ :=
    (hVM.norm.pow_const 2).aestronglyMeasurable.congr hEq.symm
  have hPt : ∀ᵐ r ∂τ, ‖V r‖^2 ≤ ‖U r‖^2 := hAE.mono (fun r hr =>
    pow_le_pow_left₀ (norm_nonneg _) (fixedRankIntrinsicReadout_norm_le hn (hL r) (h₁ r hr) (U r)) 2)
  have hIV : Integrable (fun r => ‖V r‖^2) τ := by
    apply hIU.mono' hMV
    filter_upwards [hPt] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hr
  have hInt : ∫ r, ‖V r‖^2 ∂τ ≤ ∫ r, ‖U r‖^2 ∂τ := integral_mono_ae hIV hIU hPt
  have hJ : ‖J₀‖^2 ≤ ‖J‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (fixedRankIntrinsicReadout_norm_le hn zero_lt_one le_rfl J) 2
  refine ⟨hIV,(add_le_add hInt hJ).trans hE,?_⟩
  intro W
  let D := R.adjoint W
  have hRD (Z : A) : ⟪R Z,W⟫_ℝ = ⟪Z.val,D.val⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right R Z W).symm
  have h := hPair D.val
  change Integrable (fun r => ⟪R (X r),W⟫_ℝ) τ ∧
    ⟪R J,W⟫_ℝ = ∫ r, ⟪R (X r),W⟫_ℝ ∂τ
  simp_rw [hRD]
  exact h

end YauGap.Selection
