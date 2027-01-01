module

public import Gap.Paper.FixedRankBorelEndpoint
public import Gap.Paper.FixedRankBorelPrimitive
public import Gap.Paper.FixedRankDistributionOperatorBand
public import Gap.Selection.MovingLevelWeakAverage

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRank_operator_m15_from_bands {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (V : MovingHeatLevel n) (T : ℝ), 2*T ≤ V.limit →
    ∀ (B : ℝ), Real.log 2 ≤ B →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    ∀ (scale : ℝ → ℝ) (hScale : ∀ r, 0 < scale r),
    (∀ r, Real.exp r ≤ T → scale r ≤ 1) →
    ∀ U : (r : ℝ) → fixedRankSobolevSpace n rank (scale r),
    Measurable (fun r => ‖U r‖^2) →
    @Measurable ℝ (fixedRankSobolevSpace n rank 1) _ (borel _) (fun r => fixedRankRescale n rank (hScale r) (U r)) →
    (∀ r, Real.exp r ≤ T →
      ‖U r‖ ≤ 5*N r ∧ ∀ j : ℤ,
      ‖squareRestrict {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B} (U r).val‖ ≤
        D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)*N r) →
    ∃ J : fixedRankSobolevSpace n rank 1,
      Integrable (fun r => ‖U r‖^2) τ ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        Integrable (fun r => ⟪(fixedRankRescale n rank (hScale r) (U r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(fixedRankRescale n rank (hScale r) (U r)).val,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hAverage⟩ := moving_level_weak_average hD hc
  refine ⟨25+C^2,by positivity,?_⟩
  intro n V T hLim B hB τ N hN scale hScale hScale₁ U hUm hRescale hClip
  let G := fixedRankSobolevSpace n rank 1
  let H := Lp (FixedRankValueJet n rank) 2 (round n)
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := roundLp_two_secondCountable n (FixedRankValueJet n rank)
  let Q (r : ℝ) : H := (fixedRankRescale n rank (hScale r) (U r)).val
  have hQ : Measurable Q := continuous_subtypeVal.measurable.comp hRescale
  have hBand (r : ℝ) (hr : Real.exp r ≤ T) (j : ℤ) :
      ‖squareRestrict {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B} (Q r)‖ ≤
        D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)*N r := by
    change ‖squareRestrict _ (scaleFirstSquare (Real.sqrt (scale r)) (U r).val)‖ ≤ _
    refine (scaleFirstSquare_restrict_le ?_ _ _).trans ((hClip r hr).2 j)
    rw [abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (hScale₁ r hr)
  obtain ⟨J,hJn,hPair⟩ := hAverage n V T hLim (FixedRankValueJet n rank) B hB N hN Q hQ G
    (Submodule.isClosed_topologicalClosure _) (fun r => (fixedRankRescale n rank (hScale r) (U r)).property) hBand
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T :=
    ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hPointwise : ∀ᵐ r ∂τ, ‖U r‖^2 ≤ 25*(N r)^2 := hAE.mono (fun r hr =>
    (pow_le_pow_left₀ (norm_nonneg _) (hClip r hr).1 2).trans_eq (by ring))
  have hUI : Integrable (fun r => ‖U r‖^2) τ :=
    (hN.const_mul 25).mono' hUm.aestronglyMeasurable
      (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPointwise)
  have hUEn := (integral_mono_ae hUI (hN.const_mul 25) hPointwise).trans_eq (integral_const_mul _ _)
  have hJEn := pow_le_pow_left₀ (norm_nonneg J) hJn 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hJEn
  exact ⟨J,hUI,(add_le_add hUEn hJEn).trans_eq (by ring),hPair⟩

/-- At a positive measurable heat length bounded by the nominal length,
both actual heat operators satisfy the full summed estimate at the same
nominal Sobolev scale. -/
theorem fixedRankDistribution_operators_Borel_M15 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ l : ℝ → ℝ, Measurable l → ∀ hl : ∀ r, 0 < l r, (∀ r, l r ≤ L r) →
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ W : SmoothFixedRankFields n rank, Measurable (fun r => ⟪Y r,fixedRankSobolevJet n rank (L r) W⟫_ℝ)) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let P r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hl r).le (Y r)
    let E r := fixedRankDistributionEnd (rank:=rank) hn (hL r) (hl r) (Y r)
    ∀ U : (r : ℝ) → fixedRankSobolevSpace n rank (L r), U = P ∨ U = E →
    ∃ J : fixedRankSobolevSpace n rank 1,
      Integrable (fun r => ‖U r‖^2) τ ∧
      (∫ r,‖U r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        Integrable (fun r => ⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ) τ ∧
        ⟪J.val,W⟫_ℝ = ∫ r,⟪(fixedRankRescale n rank (hL r) (U r)).val,W⟫_ℝ ∂τ := by
  let B := max B₁ (Real.log 2)
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  obtain ⟨D,c,hD,hc,hJet⟩ := fixedRankDistribution_band_heat_operators (rank:=rank) hB
  obtain ⟨C,hC,hM15⟩ := fixedRank_operator_m15_from_bands (rank:=rank) hD hc
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL l hlm hl hlL Y hSupp hBorel N hN hCost P E U hU
  have hLim₁ : 2*T ≤ V.limit := by nlinarith only [hLim,mul_nonneg hh.le hT.le]
  have hL₁ (r : ℝ) (hr : Real.exp r ≤ T) : L r ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos r).le hh₁).trans (hr.trans hT₁)
  have hML : Measurable L := measurable_const.mul Real.measurable_exp
  have hClip (r : ℝ) (hr : Real.exp r ≤ T) (j : ℤ) :
      let S := {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B}
      let w := D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)
      (‖P r‖ ≤ 3*N r ∧ ‖squareRestrict S (P r).val‖ ≤ w*N r) ∧
      (‖E r‖ ≤ 5*N r ∧ ‖squareRestrict S (E r).val‖ ≤ w*N r) := by
    have hL' : L r ≤ Real.exp r := mul_le_of_le_one_left (Real.exp_pos r).le hh₁
    have hTime : 2*(Real.exp r+l r) ≤ V.limit := by
      have hProd := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1+h) by positivity)
      have hLe : l r ≤ h*Real.exp r := hlL r
      nlinarith only [hProd,hLim,hLe]
    have hS : FixedRankDistributionSupported (Y r)
        {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B} :=
      fun W hW => hSupp r hr W (fun x hx => hW x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩)
    have hJets := hJet n hn V (Real.exp r) (Real.exp_pos _) (l r) (hl r) ((hlL r).trans hL') hTime
      (L r) (hL r) (hlL r) ((j:ℝ)*Real.log 2) (Y r) hS
    exact ⟨⟨hJets.1.1.trans (mul_le_mul_of_nonneg_left (hCost r hr) (by norm_num)),
      hJets.1.2.trans (mul_le_mul_of_nonneg_left (hCost r hr) (by positivity))⟩,
      ⟨hJets.2.1.trans (mul_le_mul_of_nonneg_left (hCost r hr) (by norm_num)),
      hJets.2.2.trans (mul_le_mul_of_nonneg_left (hCost r hr) (by positivity))⟩⟩
  have hN₀ (r : ℝ) (hr : Real.exp r ≤ T) : 0 ≤ N r := (norm_nonneg _).trans (hCost r hr)
  have hPm : Measurable (fun r => ‖P r‖^2) :=
    (fixedRankPrimitive_jointRepresentative hn hlm (fun r => (hl r).le) hML hL Y hBorel).1
  have hEm : Measurable (fun r => ‖E r‖^2) :=
    (fixedRankEnd_jointRepresentative hn hlm hl hML hL Y hBorel).1
  rcases hU with rfl | rfl
  · exact hM15 n V T hLim₁ B (le_max_right _ _) N hN L hL hL₁ P hPm
      (fixedRankPrimitive_rescaled_borel hn hlm (fun r => (hl r).le) hL Y hBorel)
      (fun r hr => ⟨(hClip r hr 0).1.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (hN₀ r hr)),
        fun j => (hClip r hr j).1.2⟩)
  · exact hM15 n V T hLim₁ B (le_max_right _ _) N hN L hL hL₁ E hEm
      (fixedRankEnd_rescaled_borel hn hlm hl hL Y hBorel)
      (fun r hr => ⟨(hClip r hr 0).2.1,fun j => (hClip r hr j).2.2⟩)

end YauGap.Selection
