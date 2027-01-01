module

public import Gap.Selection.RankThreeBorelM15
public import Gap.Selection.RankOneNativePrimitive

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.RankOne

open YauGap.Geometry YauGap.Selection

variable {n : ℕ}

theorem weakVector_Borel_M15 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ T > 0, T ≤ 1 → ∀ h, ∀ hh : 0 < h, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
    ∀ Y : (r : ℝ) → rankThreeSobolevSpace n (L r),
    (∀ r, IsWeakVector hn (Y r)) →
    (∀ r, Real.exp r ≤ T →
      WeakVectorSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁}) →
    (∀ W : SmoothTangent n, Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (L r) (smoothEmbed n W)⟫_ℝ)) →
    ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ‖Y r‖ ≤ N r) →
    let U r := rankThreeDistributionPrimitive hn (hL r) (hL r).le (Y r)
    let P r := rankOneNativeJet hn (hL r) (U r)
    let Q r := rankOneNativeJet hn zero_lt_one (rankThreeRescale n (hL r) (U r))
    @Measurable ℝ (Lp (ValueJet n) 2 (round n)) _ (borel _) Q ∧
    ∃ J : Lp (ValueJet n) 2 (round n), J ∈ graph n ∧
      Integrable (fun r => ‖P r‖^2) τ ∧
      (∫ r,‖P r‖^2 ∂τ)+‖J‖^2 ≤ C*(∫ r,(N r)^2 ∂τ) ∧
      ∀ W : Lp (ValueJet n) 2 (round n),
        Integrable (fun r => ⟪Q r,W⟫_ℝ) τ ∧ ⟪J,W⟫_ℝ = ∫ r,⟪Q r,W⟫_ℝ ∂τ := by
  obtain ⟨C,hC,hEstimate⟩ := rankThreeDistribution_Borel_M15 hB₁
  refine ⟨2*C,by positivity,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hLim τ L hL Y hWeak hSup hBorel N hN hCost U P Q
  have hSupport (r : ℝ) (hr : Real.exp r ≤ T) :
      RankThreeDistributionSupported (Y r) {x | ‖x‖ = Real.sqrt n ∧ |V.level (Real.exp r) x| ≤ B₁} :=
    (hWeak r).support_to_rankThree hn (hSup r hr)
  have hBorel₃ (W : SmoothRankThreeFields n) : Measurable (fun r => ⟪Y r,rankThreeSobolevJet n (L r) W⟫_ℝ) := by
    have he (r : ℝ) : ⟪Y r,rankThreeSobolevJet n (L r) W⟫_ℝ =
        ⟪Y r,rankThreeSobolevJet n (L r) (smoothEmbed n (tangentReduce hn W))⟫_ℝ := (hWeak r) W
    simpa only [he] using hBorel (tangentReduce hn W)
  let A := rankThreeSobolevSpace n 1
  let B := Lp (ValueJet n) 2 (round n)
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  letI : SecondCountableTopology B := roundLp_two_secondCountable n (ValueJet n)
  let X r := rankThreeRescale n (hL r) (U r)
  have hLm : Measurable L := measurable_const.mul Real.measurable_exp
  have hX : Measurable X := rankThreePrimitive_rescaled_borel hn hLm (fun r => (hL r).le) hL Y hBorel₃
  let R := rankOneNativeJet hn zero_lt_one
  have hQ : Measurable Q := R.continuous.measurable.comp hX
  refine ⟨hQ,?_⟩
  obtain ⟨J₃,hI,hE,hTest⟩ := hEstimate n hn V T hT hT₁ h hh hh₁ hLim Y hSupport hBorel₃ N hN hCost
  let J := R J₃
  have hP : Measurable P := by
    have he : P = (fun r => scaleFirstSquare (Real.sqrt (L r)⁻¹) (Q r)) :=
      funext (fun r => rankOneNativeJet_unscale hn (hL r) (U r))
    rw [he]
    exact scaleFirstSquare_measurable (Real.continuous_sqrt.measurable.comp hLm.inv) hQ
  have hnP (r : ℝ) : ‖P r‖^2 ≤ 2*‖U r‖^2 := by
    have hb := ((rankOneNativeJet hn (hL r)).le_opNorm (U r)).trans
      (mul_le_mul_of_nonneg_right (rankOneNativeJet_norm hn (hL r)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by
      rw [mul_pow,Real.sq_sqrt (by norm_num)])
  have hIP : Integrable (fun r => ‖P r‖^2) τ :=
    (hI.const_mul 2).mono' (hP.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun r => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hnP r))
  have hnJ : ‖J‖^2 ≤ 2*‖J₃‖^2 := by
    have hb := (R.le_opNorm J₃).trans
      (mul_le_mul_of_nonneg_right (rankOneNativeJet_norm hn zero_lt_one) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by
      rw [mul_pow,Real.sq_sqrt (by norm_num)])
  have hE' : (∫ r,‖P r‖^2 ∂τ)+‖J‖^2 ≤ (2*C)*(∫ r,(N r)^2 ∂τ) := by
    have hv := (integral_mono hIP (hI.const_mul 2) hnP).trans_eq (integral_const_mul _ _)
    calc
      _ ≤ 2*(∫ r,‖U r‖^2 ∂τ)+2*‖J₃‖^2 := add_le_add hv hnJ
      _ = 2*((∫ r,‖U r‖^2 ∂τ)+‖J₃‖^2) := by ring
      _ ≤ (2*C)*(∫ r,(N r)^2 ∂τ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hE (by norm_num)
  refine ⟨J,rankOneNativeJet_graph hn J₃,hIP,hE',?_⟩
  intro W
  let Cw := ContinuousLinearMap.adjoint R W
  have he (r : ℝ) : ⟪Q r,W⟫_ℝ = ⟪(X r).val,Cw.val⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right R (X r) W).symm
  have hj : ⟪J,W⟫_ℝ = ⟪J₃.val,Cw.val⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right R J₃ W).symm
  have hw := hTest Cw.val
  exact ⟨by simp_rw [he]; exact hw.1,by simp_rw [he,hj]; exact hw.2⟩

end YauGap.RankOne
