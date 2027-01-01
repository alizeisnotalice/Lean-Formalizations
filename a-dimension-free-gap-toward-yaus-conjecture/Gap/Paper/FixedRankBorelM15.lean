module

public import Gap.Paper.FixedRankBorelPrimitive

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- The physical logarithmic-time primitive estimate using only Borel
pairings of the source with each fixed smooth test. -/
theorem fixedRankDistribution_Borel_M15 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ)) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL r).le (Y r)
    ∃ J : fixedRankSobolevSpace n rank 1,
      Integrable (fun r => ‖U r‖^2) τ ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        Integrable (fun r => ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hEstimate⟩ := fixedRankDistribution_summed_level_heat_energy (rank:=rank) hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL Y hY hBorel N hN hCost U
  have hML : Measurable L := measurable_const.mul Real.measurable_exp
  obtain ⟨hUm,Z,hZ,hZeq⟩ := fixedRankPrimitive_jointRepresentative hn hML (fun r => (hL r).le)
    hML hL Y hBorel
  obtain ⟨J,hJ,hE,hPair,hI⟩ := hEstimate n hn V T hT hT₁ h hh hh₁ hLim Y hY N hN hCost
    hUm.aestronglyMeasurable Z hZ hZeq
  let J₁ : fixedRankSobolevSpace n rank 1 := ⟨J,(fixedRankRoundH1JetClosure_eq n rank) ▸ hJ⟩
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T :=
    ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hu : Integrable (fun r => ‖U r‖^2) τ := by
    apply (hN.const_mul 9).mono' hUm.aestronglyMeasurable
    filter_upwards [hAE] with r hr
    have hP := fixedRankDistributionPrimitive_norm (rank:=rank) hn (hL r) (hL r).le
    rw [div_self (hL r).ne',show (2:ℝ)+1 = 3 by norm_num] at hP
    have hV : ‖U r‖ ≤ 3*N r := by
      have hU := (fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL r).le).le_opNorm (Y r)
      exact (hU.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hCost r hr) (by norm_num))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hV 2).trans_eq (by ring)
  refine ⟨J₁,hu,hE,?_⟩
  intro W
  let w := (Lp.aestronglyMeasurable W).mk W
  have hw : StronglyMeasurable w := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk
  have hew : (fun x => W x) =ᵐ[round n] w := (Lp.aestronglyMeasurable W).ae_eq_mk
  have hWLp : MemLp w 2 (round n) := (memLp_congr_ae hew).1 (Lp.memLp W)
  have hWI := (memLp_two_iff_integrable_sq_norm hWLp.aestronglyMeasurable).1 hWLp
  have hEq (r : ℝ) : ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ =
      ∫ x,⟪Z r x,W x⟫_ℝ ∂round n := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hZeq r).symm.mono (fun x hx => congrArg (fun z => ⟪z,W x⟫_ℝ) hx))
  have hEq' (r : ℝ) : ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ =
      ∫ x,⟪Z r x,w x⟫_ℝ ∂round n :=
    (hEq r).trans (integral_congr_ae (hew.mono fun x hx => congrArg (fun z => ⟪Z r x,z⟫_ℝ) hx))
  refine ⟨?_,?_⟩
  · simp_rw [hEq']
    exact hI w hw hWI
  · change ⟪J,W⟫_ℝ = _
    exact (hPair W).trans (integral_congr_ae (ae_of_all τ fun r => (hEq r).symm))

end YauGap.Selection
