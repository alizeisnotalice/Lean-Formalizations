module

public import Gap.Paper.FixedRankDistributionRescale
public import Gap.Selection.WeakSquareTimeAverage
public import Gap.Selection.LocalizedHeatJetOccupation
public import Gap.Selection.ActualDyadicPartition

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- Both M15 estimates for the genuine supported rank-three Sobolev-dual
sources. Measurability of the primitive jets is given by a measurable
spacetime representative of the unscaled jet and a measurable scaled energy. -/
theorem fixedRankDistribution_summed_level_heat {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ Y : (r : ℝ) → fixedRankSobolevSpace n rank (L r),
    (∀ r, Real.exp r ≤ T →
      FixedRankDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := fixedRankDistributionPrimitive (rank:=rank) hn (hL r) (hL r).le (Y r)
    AEStronglyMeasurable (fun r => ‖U r‖^2) τ →
    ∀ Z : ℝ → Amb n → FixedRankValueJet n rank, StronglyMeasurable (Function.uncurry Z) →
    (∀ r, Z r =ᵐ[round n] scaleFirstSquare (Real.sqrt (L r)) (U r).val) →
    (∫ r,‖U r‖^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
    ∃ J : Lp (FixedRankValueJet n rank) 2 (round n), J ∈ fixedRankRoundH1JetClosure n rank ∧
      ‖J‖ ≤ C*Real.sqrt (∫ r,(N r)^2 ∂τ) ∧
      (∀ W : Lp (FixedRankValueJet n rank) 2 (round n),
        ⟪J,W⟫_ℝ = ∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ) ∧
      ∀ W : Amb n → FixedRankValueJet n rank, StronglyMeasurable W → Integrable (fun x => ‖W x‖^2) (round n) →
        Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ := by
  let B := max B₁ (Real.log 2)
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  obtain ⟨D,c,hD,hc,hJet⟩ := fixedRankDistribution_band_jet (rank:=rank) hB
  let w (j : ℤ) := D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)
  let K : ℝ := 8*Real.log 2+Real.log (2^53)/48
  have hK : 0 ≤ K := by
    have h₁ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h₂ : 0 ≤ Real.log ((2:ℝ)^53) := Real.log_nonneg (by norm_num)
    unfold K
    positivity
  have hw : Summable w := by
    have h := summable_integer_gaussian (c := c*(Real.log 2)^2)
      (mul_pos hc (sq_pos_of_pos (Real.log_pos (by norm_num))))
    have he : w = fun j : ℤ => D*Real.exp (-(c*(Real.log 2)^2)*(j:ℝ)^2) := by
      funext j
      unfold w
      congr 2
      ring
    rw [he]
    exact h.mul_left _
  have hw₀ (j : ℤ) : 0 ≤ w j := by unfold w; positivity
  let C := 1+(∑' j,w j)*Real.sqrt K
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (tsum_nonneg hw₀) (Real.sqrt_nonneg _))
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL Y hY N hN hDual U hHum Z hZ hZeq
  have hτ : τ = volume.restrict {r | Real.exp r ≤ T} := rfl
  have hTime (r : ℝ) (hr : Real.exp r ≤ T) : 2*(Real.exp r+L r) ≤ V.limit := by
    have hProd := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1+h) by positivity)
    change 2*(Real.exp r+h*Real.exp r) ≤ _
    nlinarith only [hProd,hLim]
  have hL₁ (r : ℝ) (hr : Real.exp r ≤ T) : L r ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos r).le hh₁).trans (hr.trans hT₁)
  have hClip (r : ℝ) (hr : Real.exp r ≤ T) (j : ℤ) :
      ‖U r‖ ≤ 3*‖Y r‖ ∧ ‖squareRestrict
        {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B} (U r).val‖ ≤ w j*‖Y r‖ := by
    have hL' : L r ≤ Real.exp r := mul_le_of_le_one_left (Real.exp_pos r).le hh₁
    have hSupp : FixedRankDistributionSupported (Y r)
        {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B} := by
      intro W hW
      exact hY r hr W (fun x hx => hW x ⟨hx.1,hx.2.trans (le_max_left _ _)⟩)
    exact hJet n hn V (Real.exp r) (Real.exp_pos _) (L r) (hL r) hL' (hTime r hr)
      ((j:ℝ)*Real.log 2) (Y r) hSupp
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := by
    rw [hτ]
    exact ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hTop : ∀ᵐ r ∂τ, ‖U r‖^2 ≤ 9*(N r)^2 := by
    filter_upwards [hAE] with r hr
    have hb := (hClip r hr 0).1.trans (mul_le_mul_of_nonneg_left (hDual r hr) (by norm_num))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
  have hInt : Integrable (fun r => ‖U r‖^2) τ :=
    (hN.const_mul 9).mono' hHum (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hTop)
  refine ⟨(integral_mono_ae hInt (hN.const_mul 9) hTop).trans_eq (integral_const_mul _ _),?_⟩
  let ℓ (p : ℝ × Amb n) := V.level (Real.exp p.1) p.2
  let S := logarithmicDyadicBands ℓ
  have hℓ : Measurable ℓ :=
    V.measurable_level.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hS : ∀ j, MeasurableSet (S j) := logarithmicDyadicBands_measurable hℓ
  have hOcc (j : ℤ) : ∀ᵐ x ∂round n, τ {r | (r,x) ∈ S j} ≤ ENNReal.ofReal K := by
    filter_upwards [round_support n] with x hx
    have hsx : MeasurableSet {r | (r,x) ∈ S j} :=
      (hS j).preimage (measurable_id.prodMk measurable_const)
    rw [hτ,Measure.restrict_apply hsx]
    refine (measure_mono (t := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ V.level (Real.exp a) x ∧
      V.level (Real.exp a) x < ((j:ℝ)+1)*Real.log 2}) ?_).trans ?_
    · intro r hr
      exact ⟨hr.2,hr.1.1,hr.1.2⟩
    · have hTU : 2*T ≤ V.limit := by
        have h := mul_nonneg hh.le hT.le
        nlinarith only [hLim,h]
      exact V.occupation T hTU j x hx
  let Q r := scaleFirstSquare (Real.sqrt (L r)) (U r).val
  have hZ₂ (r : ℝ) : MemLp (Z r) 2 (round n) :=
    (memLp_congr_ae (hZeq r)).2 (Lp.memLp (Q r))
  have hZint (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    (memLp_two_iff_integrable_sq_norm (hZ₂ r).aestronglyMeasurable).1 (hZ₂ r)
  have hCover (r : ℝ) : (⋃ j : ℤ, {x | (r,x) ∈ S j}) = (univ : Set (Amb n)) :=
    logarithmicDyadicBands_cover (fun x => ℓ (r,x))
  have hDisj (r : ℝ) : Pairwise (Disjoint on fun j => {x | (r,x) ∈ S j}) :=
    logarithmicDyadicBands_disjoint (fun x => ℓ (r,x))
  have hLocal (j : ℤ) : ∀ᵐ r ∂τ,
      (∫ x in {x | (r,x) ∈ S j},‖Z r x‖^2 ∂round n) ≤ (w j)^2*(N r)^2 := by
    filter_upwards [hAE] with r hr
    let Bset := {x : Amb n | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B}
    have hSubset : {x | (r,x) ∈ S j} ⊆ Bset := by
      intro x hx
      exact (logarithmicDyadicBands_abs ℓ hx).trans (le_max_right _ _)
    have hZI : (fun x => ‖Z r x‖^2) =ᵐ[(round n).restrict Bset] (fun x => ‖Q r x‖^2) :=
      ae_restrict_of_ae ((hZeq r).mono (fun _ hx => congrArg (fun z : FixedRankValueJet n rank => ‖z‖^2) hx))
    refine (setIntegral_mono_set (hZint r).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hSubset)).trans ?_
    rw [integral_congr_ae hZI,← squareRestrict_normSq]
    have hScaled := scaleFirstSquare_restrict_le (a := Real.sqrt (L r))
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hL₁ r hr)) Bset (U r).val
    have hb := hScaled.trans ((hClip r hr j).2.trans (mul_le_mul_of_nonneg_left (hDual r hr) (hw₀ j)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (mul_pow _ _ _)
  have hBound (W : Amb n → FixedRankValueJet n rank) (hW : StronglyMeasurable W)
      (hWI : Integrable (fun x => ‖W x‖^2) (round n)) :
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        (C*Real.sqrt (∫ r,(N r)^2 ∂τ))*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
    obtain ⟨hI,hB⟩ := integrate_occupied_jet_bands_integrable τ hS hDisj hCover hK hOcc
      hZ hZint hW hWI hN (ae_of_all _ fun _ => sq_nonneg _) hw hw₀ hLocal
    refine ⟨hI,hB.trans ?_⟩
    have hC₁ : (∑' j,w j)*Real.sqrt K ≤ C := le_add_of_nonneg_left zero_le_one
    calc
      _ = ((∑' j,w j)*Real.sqrt K)*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hMem : ∀ r, (hZ₂ r).toLp (Z r) ∈ fixedRankRoundH1JetClosure n rank := by
    intro r
    have he : (hZ₂ r).toLp (Z r) = Q r := by
      apply Lp.ext
      exact (MemLp.coeFn_toLp (hZ₂ r)).trans (hZeq r)
    rw [he]
    exact fixedRankRescaleJet_mem (hL r) (U r)
  obtain ⟨J,hJ,hJn,hPair⟩ := weak_square_time_average_exists hZ₂ (fixedRankRoundH1JetClosure n rank)
    (Submodule.isClosed_topologicalClosure _) (ae_of_all _ hMem)
    (mul_nonneg hC.le (Real.sqrt_nonneg _)) hBound
  exact ⟨J,hJ,hJn,hPair,fun W hW hWI => (hBound W hW hWI).1⟩

end YauGap.Selection
