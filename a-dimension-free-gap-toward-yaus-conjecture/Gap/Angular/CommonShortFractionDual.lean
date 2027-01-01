module

public import Gap.Angular.ActualCommonMellinDual
public import Gap.Angular.ActualSingleMellinAverage
public import Gap.Angular.BorelRankThreePrimitive
public import Gap.Angular.MovingDualTransitionAbsorption
public import Gap.Angular.MovingDualBandSummation
public import Gap.Angular.W16TrajectorySum

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

/-- The physical dyadic pairing estimate at every fixed short heat
fraction. Neither the number of active bands nor the fraction enters
the resulting constant. -/
theorem actual_common_fraction_full_distribution {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {s : ℝ} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
      (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {T : ℝ}, 0 < T → T ≤ 1 → 4*T ≤ S.U →
      let v := S.scale
      let O := {r : ℝ | Real.exp r ≤ T}
      let ν := volume.restrict O
      ∀ (Z : (r : ℝ) → rankThreeSobolevSpace n (Real.exp r))
        (Y : ℤ → (r : ℝ) → rankThreeSobolevSpace n (Real.exp r)),
      (∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Z r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ j, ∀ F : SmoothRankThreeFields n, Measurable (fun r ↦ ⟪Y j r,rankThreeSobolevJet n (Real.exp r) F⟫_ℝ)) →
      (∀ r, ∃ I : Finset ℤ, ∀ j ∉ I, Y j r = 0) →
      (∀ r ∈ O, RankThreeDistributionSupported (Z r) {x | ‖x‖ = Real.sqrt n ∧ |Real.log (v (Real.exp r) x)-Real.log s| ≤ B}) →
      (∀ j, ∀ r ∈ O, RankThreeDistributionSupported (Y j r) {x | ‖x‖ = Real.sqrt n ∧
        |Real.log (v (Real.exp r) x)-Real.log s-(j:ℝ)*Real.log 2| ≤ B}) →
      MemLp (fun r ↦ ‖Z r‖) 2 ν →
      ∀ (J : ℤ → ℝ → ℝ) (W : Amb n → ℝ) (KJ KW : ℝ),
      0 ≤ KJ → 0 ≤ KW → (∀ j, Integrable (J j) ν) → (∀ j, ∫ r,J j r ∂ν ≤ KJ) →
      (∀ j, ∀ r ∈ O, 0 ≤ J j r) →
      (∀ j, ∀ r ∈ O,
        let t := Real.exp r
        let S := v t ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
        let E := v t ⁻¹' Icc (s/t^18) (2*(s/t^18))
        let m := ∫ x in S∩E,W x ∂weighted ρ
        0 ≤ m ∧ m ≤ KW ∧ ‖Y j r‖^2 ≤ D*((1+(2:ℝ)^j)*J j r+(2:ℝ)^j*s/t*m)) →
      ∀ (η : ℝ) (hη : η ∈ Ioc 0 1),
      let g r := ⟪∑' j,Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
        (mul_nonneg hη.1.le (Real.exp_nonneg r)) (Z r)⟫_ℝ
      Measurable g ∧ Integrable (fun r ↦ |g r|) ν ∧
      (∫ r,|g r| ∂ν) ≤ C*Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW) := by
  obtain ⟨A₀,a,hA₀,ha,hW12⟩ := actual_common_mellin_endpoint_dual
  let B₀ := 2*(max 0 B+4)+2
  let N := B₀+144*Real.log 2
  have hN : 0 ≤ N := by unfold N B₀; positivity
  obtain ⟨L,hL,hAbsorb⟩ := moving_dual_transition_absorption (B := B₀) ha hD hA₀.le
  obtain ⟨C,hC,hSum⟩ := moving_dual_band_gaussian_summation (c := a/2) (by positivity)
  let C₀ := 2*(1+L)*C*Real.exp ((9/16)*N)*Real.sqrt 2
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  intro n hn ρ A s p h ι S hs T hT hT₁ hTime v O ν Z Y hZm hYm hFin hZs hYs hZn
    J W KJ KW hKJ hKW hJInt hJB hJ₀ hCost η hη g
  let F (j : ℤ) (r : ℝ) := ⟪Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r)
    (mul_nonneg hη.1.le (Real.exp_nonneg r)) (Z r)⟫_ℝ
  let w (j : ℤ) := Real.sqrt (1+(2:ℝ)^j)*Real.exp (-(a/2)*(max 0 (|(j:ℝ)| *Real.log 2-N))^2)
  have hws (j : ℤ) : 0 ≤ w j := by unfold w; positivity
  have hw := hSum N hN
  have hLm : Measurable (fun r : ℝ ↦ η*Real.exp r) := Real.measurable_exp.const_mul _
  have hPairm (j : ℤ) : Measurable (F j) :=
    rankThreePrimitive_pair_borel hn hLm (fun r ↦ mul_nonneg hη.1.le (Real.exp_nonneg r))
      Real.exp_pos (Y j) Z (hYm j) hZm
  have hgm : Measurable g :=
    rankThreePrimitive_pair_borel hn hLm (fun r ↦ mul_nonneg hη.1.le (Real.exp_nonneg r))
      Real.exp_pos (fun r ↦ ∑' j,Y j r) Z (rankThreeTrajectory_tsum_borel Y hYm hFin) hZm
  let Q j r := Real.sqrt (J j r)+Real.sqrt (s*KW)*Real.exp r
  have hO : MeasurableSet O := measurableSet_le Real.measurable_exp measurable_const
  have hOE : O = Iic (Real.log T) := by
    ext r; change Real.exp r ≤ T ↔ r ≤ Real.log T
    exact ⟨fun hr ↦ (Real.exp_le_exp).mp (by rwa [Real.exp_log hT]),
      fun hr ↦ (Real.exp_le_exp.mpr hr).trans_eq (Real.exp_log hT)⟩
  have hExpI : Integrable (fun r : ℝ ↦ (Real.exp r)^2) ν := by
    have h := integrableOn_exp_mul_Iic (a := 2) (by norm_num) (Real.log T)
    rw [← hOE] at h
    exact h.congr (ae_of_all _ fun r ↦ by
      change Real.exp (2*r) = (Real.exp r)^2
      rw [pow_two,← Real.exp_add]; congr 1; ring)
  have hExpB : (∫ r,(Real.exp r)^2 ∂ν) ≤ 1 := by
    have hExp : Integrable Real.exp ν := by unfold ν; rw [hOE]; exact integrableOn_exp_Iic _
    have hLe := integral_mono_ae hExpI hExp (by
      filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
      exact pow_le_of_le_one (Real.exp_nonneg r) (hr.trans hT₁) (by norm_num : (2:ℕ) ≠ 0))
    unfold ν at hLe
    rw [hOE,integral_exp_Iic,Real.exp_log hT] at hLe
    simpa only [ν,hOE] using hLe.trans hT₁
  have hQ₁ (j : ℤ) : MemLp (fun r ↦ Real.sqrt (J j r)) 2 ν := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable (hJInt j).aestronglyMeasurable)).2
      ((hJInt j).congr ?_)
    filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
    exact (Real.sq_sqrt (hJ₀ j r hr)).symm
  have hQ₂ : MemLp (fun r ↦ Real.sqrt (s*KW)*Real.exp r) 2 ν :=
    ((memLp_two_iff_integrable_sq Real.continuous_exp.aestronglyMeasurable).2 hExpI).const_mul _
  have hQP (j : ℤ) : MemLp (Q j) 2 ν := (hQ₁ j).add hQ₂
  have hQB (j : ℤ) : (∫ r,(Q j r)^2 ∂ν) ≤ 2*(KJ+s*KW) := by
    have hQR : Integrable (fun r ↦ 2*(J j r+s*KW*(Real.exp r)^2)) ν := ((hJInt j).add (hExpI.const_mul _)).const_mul _
    have hLe := integral_mono_ae ((memLp_two_iff_integrable_sq (hQP j).aestronglyMeasurable).mp (hQP j)) hQR (by
      filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
      unfold Q
      have h₁ := Real.sq_sqrt (hJ₀ j r hr)
      have h₂ := Real.sq_sqrt (mul_nonneg hs.le hKW)
      nlinarith only [sq_nonneg (Real.sqrt (J j r)-Real.sqrt (s*KW)*Real.exp r),h₁,
        congrArg (fun z : ℝ ↦ z*(Real.exp r)^2) h₂])
    rw [integral_const_mul,integral_add (hJInt j) (hExpI.const_mul _),integral_const_mul] at hLe
    nlinarith only [hLe,hJB j,mul_le_of_le_one_right (mul_nonneg hs.le hKW) hExpB]
  have hP (j : ℤ) : ∀ᵐ r ∂ν, |F j r| ≤ (2*L*w j)*(‖Z r‖*Q j r) := by
    filter_upwards [ae_restrict_mem (μ := volume) hO] with r hr
    let t := Real.exp r
    have ht : 0 < t := Real.exp_pos _
    have ht₁ : t ≤ 1 := hr.trans hT₁
    have hfrac : η*t ≤ t := mul_le_of_le_one_left ht.le hη.2
    have htime : 2*(t+η*t) ≤ S.U := by linarith only [hfrac,show t ≤ T from hr,hTime]
    have hzT : η ≤ t^(-(1/12:ℝ)) := hη.2.trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (by norm_num))
    have hW := hW12 hn S hs ht (mul_pos hη.1 ht) htime le_rfl B j (Y j r) (Z r) (hYs j r hr) (hZs r hr)
    obtain ⟨hm,hmB,hY⟩ := hCost j r hr
    have he := hAbsorb (v t) W (weighted ρ) hs ht ht₁ hη.1.le hη.2 hzT (hJ₀ j r hr) hKW
      (norm_nonneg (Y j r)) (norm_nonneg (Z r)) j hm hmB hY hW
    exact he.trans_eq (by unfold w N Q t; rw [show (1+(1:ℝ)) = 2 by norm_num]; ring)
  let P := Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (2*(KJ+s*KW))
  have hQI (j : ℤ) : Integrable (fun r ↦ ‖Z r‖*Q j r) ν := hZn.integrable_mul (hQP j)
  have hNN (r : ℝ) (j : ℤ) : 0 ≤ Q j r := by unfold Q; positivity
  have hPB (j : ℤ) : (∫ r,‖Z r‖*Q j r ∂ν) ≤ P := by
    have hh := integral_abs_mul_le_sqrt_mul_sqrt hZn (hQP j)
    simp_rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (hNN _ j)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQB j)) (Real.sqrt_nonneg _))
  have hFI (j : ℤ) : Integrable (fun r ↦ |F j r|) ν :=
    ((hQI j).const_mul _).mono' ((continuous_abs.measurable.comp (hPairm j)).aestronglyMeasurable)
      ((hP j).mono fun r hr ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hr)
  have hFB (j : ℤ) : (∫ r,|F j r| ∂ν) ≤ (2*L)*w j*P := by
    calc
      _ ≤ ∫ r,(2*L*w j)*(‖Z r‖*Q j r) ∂ν := integral_mono_ae (hFI j) ((hQI j).const_mul _) (hP j)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hPB j) (by positivity)
  have hG (r : ℝ) : ENNReal.ofReal |g r| ≤ ∑' j,ENNReal.ofReal |F j r| := by
    obtain ⟨I,hI⟩ := hFin r
    have he : |g r| ≤ ∑ j ∈ I,|F j r| := by
      change |⟪∑' j,Y j r,rankThreeDistributionPrimitive hn (Real.exp_pos r) _ (Z r)⟫_ℝ| ≤ _
      rw [tsum_eq_sum hI, sum_inner]
      exact Finset.abs_sum_le_sum_abs _ _
    exact (ENNReal.ofReal_le_ofReal he).trans
      ((ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ abs_nonneg (F j r))).le.trans (sum_le_tsum I))
  have hFinB (I : Finset ℤ) :
      (∫⁻ r,∑ j ∈ I,ENNReal.ofReal |F j r| ∂ν) ≤ ENNReal.ofReal (2*L*(C*Real.exp ((9/16)*N))*P) := by
    rw [lintegral_finsetSum I (f := fun j r ↦ ENNReal.ofReal |F j r|) fun j _ ↦ ((continuous_abs.measurable.comp (hPairm j)).ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hFI _) (ae_of_all _ fun _ ↦ abs_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ j ∈ I,(2*L)*w j*P := Finset.sum_le_sum fun j _ ↦ hFB j
      _ = (2*L)*(∑ j ∈ I,w j)*P := by rw [Finset.mul_sum,Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((hw.1.sum_le_tsum I (fun j _ ↦ hws j)).trans hw.2) (by positivity)) (by unfold P; positivity)
  have hBudget : (∫⁻ r,ENNReal.ofReal |g r| ∂ν) ≤ ENNReal.ofReal (2*L*(C*Real.exp ((9/16)*N))*P) := by
    refine (lintegral_mono hG).trans ?_
    rw [lintegral_tsum (f := fun j r ↦ ENNReal.ofReal |F j r|) (fun j ↦ ((continuous_abs.measurable.comp (hPairm j)).ennreal_ofReal).aemeasurable),
      ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro I
    rw [← lintegral_finsetSum I (f := fun j r ↦ ENNReal.ofReal |F j r|) fun j _ ↦ ((continuous_abs.measurable.comp (hPairm j)).ennreal_ofReal)]
    exact hFinB I
  have hGI : Integrable (fun r ↦ |g r|) ν := by
    refine ⟨(continuous_abs.measurable.comp hgm).aestronglyMeasurable,?_⟩
    change ∫⁻ r,‖|g r|‖ₑ ∂ν < ⊤
    simpa only [Real.eNorm_eq_ofReal_abs,abs_abs] using hBudget.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgm,hGI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGI (ae_of_all _ fun _ ↦ abs_nonneg _)] at hBudget
  have hB₀ : 0 ≤ 2*L*(C*Real.exp ((9/16)*N))*P := by unfold P; positivity
  have hB := (ENNReal.ofReal_le_ofReal_iff hB₀).mp hBudget
  have hSR : 0 ≤ Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW) := by positivity
  rw [show P = Real.sqrt 2*(Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW)) by
    unfold P; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring] at hB
  refine hB.trans ?_
  calc
    _ = (2*L*(C*Real.exp ((9/16)*N))*Real.sqrt 2)*
        (Real.sqrt (∫ r,‖Z r‖^2 ∂ν)*Real.sqrt (KJ+s*KW)) := by ring
    _ ≤ _ := by
      rw [mul_assoc C₀]
      apply mul_le_mul_of_nonneg_right _ hSR
      calc
        _ = (2*L)*(C*Real.exp ((9/16)*N)*Real.sqrt 2) := by ring
        _ ≤ (2*(1+L))*(C*Real.exp ((9/16)*N)*Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
        _ = _ := by ring

end YauGap.Geometry
