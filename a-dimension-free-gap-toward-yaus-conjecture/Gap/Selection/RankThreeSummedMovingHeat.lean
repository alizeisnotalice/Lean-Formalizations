module

public import Gap.Selection.RankThreeMovingJet
public import Gap.Selection.ActualMovingScaleMeasurable
public import Gap.Selection.ActualDyadicPartition
public import Gap.Selection.LocalizedHeatJetOccupation

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

abbrev RankThreeValueJet (n : ℕ) := WithLp 2 (RankThree n × RankThreeLieJetSpace n)

/-- The squared energy integrated in logarithmic time and the estimate
for the summed jet against a fixed volume test. The forcing fields are
smooth in space, with no smoothness in log time required. -/
theorem rankThree_summed_actual_heat_jet {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (ρ : Amb n → ℝ) (A : Amb n → End n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (s ε b M : ℝ), 0 < s → ∀ hε : 0 < ε, 0 ≤ b → 0 ≤ M →
    ∀ (u q : RoundDomain n), (∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M) →
      weightedH2Value p q ≠ 0 →
    (∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0) →
    ∀ T > 0, T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ ε^2/32 →
    ∀ F : ℝ → Amb n → RankThree n, (∀ r, ContDiff ℝ ∞ (F r)) →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let L r := h*Real.exp r
    (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
      B₁ < |Real.log (v (Real.exp r) x)-Real.log s| → F r x = 0) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ RankThreeDualBound (L r) (F r) (N r)) →
    let U r := rankThreeHeatPrimitiveSingle hn (L r) (F r)
    let Z r := rankThreeScaledCutJet 1 (fun _ => 1) (U r)
    AEStronglyMeasurable (fun r => (rankThreeRoundH1 (L r) (U r))^2) τ →
    StronglyMeasurable (Function.uncurry Z) →
    (∫ r,(rankThreeRoundH1 (L r) (U r))^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
    ∀ W : Amb n → RankThreeValueJet n, StronglyMeasurable W →
      Integrable (fun x => ‖W x‖^2) (round n) →
      Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
  let B := max B₁ (Real.log 2)
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  obtain ⟨D,c,hD,hc,hJet⟩ := rankThreePrimitive_moving_band_jet hB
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
  intro n hn ρ A p pair s ε b M hs hε hb hM u q hq hq₀ hu T hT hT₁ h hh hh₁ hLim
    F hF τ v L hSupport N hN hDual U Z hHum hZ
  have hτ : τ = volume.restrict {r | Real.exp r ≤ T} := rfl
  have hLr (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
  have hTval (r : ℝ) (hr : Real.exp r ≤ T) : Real.exp r ≤ ε^2/32 := by
    have hprod := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1+h) by linarith only [hh]) hT.le
    exact hr.trans (by simpa only [one_mul] using hprod.trans hLim)
  have hClip (r : ℝ) (hr : Real.exp r ≤ T) :
      rankThreeRoundH1 (L r) (U r) ≤ 3*N r ∧ ∀ j : ℤ,
      Real.sqrt (∫ x in {x | |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B},
        ‖rankThreeScaledCutJet (L r) (fun _ => 1) (U r) x‖^2 ∂round n) ≤ w j*N r := by
    have hR : 0 < Real.exp r := Real.exp_pos _
    have hL : L r ≤ Real.exp r := mul_le_of_le_one_left hR.le hh₁
    have hTL : 2*(Real.exp r+L r) ≤ ε^2/32 := by
      have hProd := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(1+h) by positivity)
      change 2*(Real.exp r+h*Real.exp r) ≤ _
      nlinarith only [hProd,hLim]
    have hF₁ (x : Amb n) (hx : ‖x‖ = Real.sqrt n)
        (hB' : B < |Real.log (v (Real.exp r) x)-Real.log s|) : F r x = 0 :=
      hSupport r hr x hx ((le_max_left _ _).trans_lt hB')
    have hAt (j : ℤ) := hJet n hn ρ A p pair s ε b M hs hε hb hM u q hq hq₀ hu
      (Real.exp r) hR (L r) (hLr r) hL hTL ((j:ℝ)*Real.log 2) (F r) (hF r)
      hF₁ (N r) (hDual r hr).1 (hDual r hr).2
    exact ⟨(hAt 0).1,fun j => (hAt j).2⟩
  have hYr (r : ℝ) : ContDiff ℝ ∞ (U r) := rankThreeHeatPrimitiveSingle_contDiff hn (hLr r).le (hF r)
  have hSet : MeasurableSet {r | Real.exp r ≤ T} := measurableSet_le Real.measurable_exp measurable_const
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := by
    rw [hτ]
    exact ae_restrict_mem hSet
  have hTop : ∀ᵐ r ∂τ, (rankThreeRoundH1 (L r) (U r))^2 ≤ 9*(N r)^2 := by
    filter_upwards [hAE] with r hr
    exact (pow_le_pow_left₀ (rankThreeRoundH1_nonneg _ _) (hClip r hr).1 2).trans_eq (by ring)
  have hInt : Integrable (fun r => (rankThreeRoundH1 (L r) (U r))^2) τ :=
    (hN.const_mul 9).mono' hHum (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hTop)
  refine ⟨(integral_mono_ae hInt (hN.const_mul 9) hTop).trans_eq (integral_const_mul _ _),?_⟩
  intro W hW hW₂
  obtain ⟨v₀,hv₀,hv₀eq⟩ := actual_moving_scale_measurable_version hn p pair hs hε hM u q hq hu (b := b)
  let ℓ (p : ℝ × Amb n) := Real.log (v₀ (Real.exp p.1,p.2))-Real.log s
  let S := logarithmicDyadicBands ℓ
  have hℓ : Measurable ℓ :=
    (Real.measurable_log.comp (hv₀.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd))).sub
      measurable_const
  have hS : ∀ j, MeasurableSet (S j) := logarithmicDyadicBands_measurable hℓ
  have hEqLevel (r : ℝ) (hr : Real.exp r ≤ T) (x : Amb n) :
      ℓ (r,x) = Real.log (v (Real.exp r) x)-Real.log s := by
    unfold ℓ
    rw [hv₀eq (Real.exp r) (Real.exp_pos r) (hTval r hr) x]
  have hOcc (j : ℤ) : ∀ᵐ x ∂round n, τ {r | (r,x) ∈ S j} ≤ ENNReal.ofReal K := by
    filter_upwards [round_support n] with x hx
    have hsx : MeasurableSet {r | (r,x) ∈ S j} :=
      (hS j).preimage (measurable_id.prodMk measurable_const)
    rw [hτ,Measure.restrict_apply hsx]
    refine (measure_mono (t := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ Real.log (v (Real.exp a) x)-Real.log s ∧
      Real.log (v (Real.exp a) x)-Real.log s < ((j:ℝ)+1)*Real.log 2}) ?_).trans ?_
    · intro r hr
      have he := hEqLevel r hr.2 x
      exact ⟨hr.2,he ▸ hr.1.1,he ▸ hr.1.2⟩
    · have hTU : 2*T ≤ ε^2/32 := by
        have h := mul_nonneg hh.le hT.le
        nlinarith only [hLim,h]
      exact actual_dyadic_band_occupation hn p pair hs hε hb hM u q hq hq₀ hu hTU j x hx
  have hMeas (r : ℝ) : Integrable (fun x => ‖Z r x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((rankThreeScaledCutJet_continuous _ continuous_const (hYr r)).norm.pow 2)
  have hCover (r : ℝ) : (⋃ j : ℤ, {x | (r,x) ∈ S j}) = (univ : Set (Amb n)) :=
    logarithmicDyadicBands_cover (fun x => ℓ (r,x))
  have hDisj (r : ℝ) : Pairwise (Disjoint on fun j => {x | (r,x) ∈ S j}) :=
    logarithmicDyadicBands_disjoint (fun x => ℓ (r,x))
  have hLocal (j : ℤ) : ∀ᵐ r ∂τ,
      (∫ x in {x | (r,x) ∈ S j},‖Z r x‖^2 ∂round n) ≤ (w j)^2*(N r)^2 := by
    filter_upwards [hAE] with r hr
    let Bset := {x : Amb n | |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B}
    have hSubset : {x | (r,x) ∈ S j} ⊆ Bset := by
      intro x hx
      change |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B
      rw [← hEqLevel r hr x]
      exact (logarithmicDyadicBands_abs ℓ hx).trans (le_max_right _ _)
    have hI : Integrable (fun x => ‖rankThreeScaledCutJet (L r) (fun _ => 1) (U r) x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((rankThreeScaledCutJet_continuous _ continuous_const (hYr r)).norm.pow 2)
    have hL₁ : L r ≤ 1 := (mul_le_of_le_one_left (Real.exp_pos r).le hh₁).trans (hr.trans hT₁)
    have hInv : 1 ≤ (L r)⁻¹ := by simpa only [one_div] using (one_le_div (hLr r)).2 hL₁
    have hMono (x : Amb n) : ‖Z r x‖^2 ≤ ‖rankThreeScaledCutJet (L r) (fun _ => 1) (U r) x‖^2 := by
      change ‖rankThreeScaledCutJet 1 (fun _ => 1) (U r) x‖^2 ≤ _
      rw [rankThreeScaledCutJet_normSq zero_le_one,rankThreeScaledCutJet_normSq (hLr r).le]
      simp only [one_pow,one_mul,inv_one]
      exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) hInv) _
    have hE : 0 ≤ ∫ x in Bset,‖rankThreeScaledCutJet (L r) (fun _ => 1) (U r) x‖^2 ∂round n :=
      integral_nonneg fun _ => sq_nonneg _
    have hFinal := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hClip r hr).2 j) 2
    change (Real.sqrt (∫ x in Bset,‖rankThreeScaledCutJet (L r) (fun _ => 1) (U r) x‖^2 ∂round n))^2 ≤ _ at hFinal
    rw [Real.sq_sqrt hE,mul_pow] at hFinal
    refine (integral_mono (hMeas r).integrableOn hI.integrableOn hMono).trans ?_
    exact (setIntegral_mono_set hI.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hSubset)).trans hFinal
  have hBound := integrate_occupied_jet_bands_integrable τ hS hDisj hCover hK hOcc hZ hMeas hW hW₂ hN
    (ae_of_all _ fun _ => sq_nonneg _) hw hw₀ hLocal
  refine ⟨hBound.1,hBound.2.trans ?_⟩
  have hC₁ : (∑' j,w j)*Real.sqrt K ≤ C := le_add_of_nonneg_left zero_le_one
  have hNonneg₁ := Real.sqrt_nonneg (∫ r,(N r)^2 ∂τ)
  have hNonneg₂ := Real.sqrt_nonneg (∫ x,‖W x‖^2 ∂round n)
  exact (by
    calc
      _ = ((∑' j,w j)*Real.sqrt K)*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hNonneg₁) hNonneg₂)

end YauGap.Selection
