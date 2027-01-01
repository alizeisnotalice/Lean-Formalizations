module

public import Gap.Angular.ActualCommonHighCutoffBoundedJet
public import Gap.Angular.ActualCommonMovingDualBandApprox
public import Gap.Geometry.CommonLinearCutoffCurrent
public import Gap.Geometry.CommonFisherBaseBudget

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true rank-one endpoint uses the single common Fisher mass, with
only the same genuine high-transition loss as in the rank-three cost. -/
theorem actual_common_high_band_vector_dual :
    ∃ D ≥ 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
      {t : ℝ}, 0 < t → 2*t ≤ Q.U →
      ∀ j : ℤ, (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 →
      let v := Q.scale t
      let χ := movingDualBandCutoff s v j
      let H x := 1-sharpHighMovingCutoff s t v x
      let dH x := -gradS (sharpHighMovingCutoff s t v) x
      let W := Q.weight
      let dW := Transport.commonGradient Q
      let S := centralBand ((2:ℝ)^(j-3)) ((2:ℝ)^(j+3)) s Q.scale t
      let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let J := s*(∫ x in S,commonFisherBase Q x ∂weighted ρ)
      let I := s/t*(∫ x in S∩B,W x ∂weighted ρ)
      RankOne.DualBound t (fun x ↦ (χ x*ρ x) • A x (H x • dW x+W x • dH x))
        (Real.sqrt (D*(2:ℝ)^j*(J+I))) := by
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  let K := Components.traceConstant 1
  let g := 68*(L:ℝ)/Real.log 2
  have hK : 0 ≤ K := Components.traceConstant_nonneg (by norm_num)
  have hg : 0 ≤ g := div_nonneg (mul_nonneg (by norm_num) L.coe_nonneg) (Real.log_pos (by norm_num)).le
  refine ⟨16*K*(1+g^2),by positivity,?_⟩
  intro n hn ρ A p h s ι Q hs t ht htU j hsmall
  let v := Q.scale t
  let χ := movingDualBandCutoff s v j
  let H x := 1-sharpHighMovingCutoff s t v x
  let dH x := -gradS (sharpHighMovingCutoff s t v) x
  let W := Q.weight
  let dW := Transport.commonGradient Q
  let c := (2:ℝ)^(j-3)
  let C := (2:ℝ)^(j+3)
  let S := centralBand c C s Q.scale t
  let B := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
  let τ := weighted ρ
  let a x := χ x*H x
  let e x := χ x • dH x
  let d x := a x • dW x+W x • e x
  let J := s*(∫ x in S,commonFisherBase Q x ∂τ)
  let I := s/t*(∫ x in S∩B,W x ∂τ)
  let R : Transport.Range Q c C t :=
    ⟨hs,zpow_pos (by norm_num) _,zpow_right_mono₀ (by norm_num) (by omega),ht,htU,hsmall⟩
  have hC : C = 8*(2:ℝ)^j := by unfold C; rw [zpow_add₀ (by norm_num),mul_comm]; norm_num
  have hW₀ := (Q.weight_bounded hs.le).1
  have hWm := (Q.weight_bounded hs.le).2.1
  have hWi : Integrable W τ := by
    let : IsProbabilityMeasure τ := h.2.2.1.1
    exact Integrable.of_bound hWm _
      ((Q.weight_bounded hs.le).2.2.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
  obtain ⟨hH,_,hGH,hSH⟩ := actual_common_high_cutoff_bounded_jet Q hs ht htU hL
  obtain ⟨x₀,hx₀⟩ := (round_support n).exists
  have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hx₀).2.2.1.continuous
  have hS : MeasurableSet S := Transport.band_measurable Q hs.le c C t
  have hB : MeasurableSet B := isClosed_Icc.measurableSet.preimage hv.measurable
  have hχm : Measurable χ := (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hv.measurable).sub_const _).div_const _)
  have hHm : Measurable H := measurable_const.sub
    ((sharpHighScalarCutoff_smooth (div_pos hs (pow_pos ht 18))).continuous.measurable.comp hv.measurable)
  have hEm : AEStronglyMeasurable e τ := hχm.aestronglyMeasurable.smul
    (hH.2.1.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul p.weighted_le))
  have hDm : AEStronglyMeasurable d τ :=
    ((hχm.mul hHm).aestronglyMeasurable.smul (Transport.commonGradient_measurable Q)).add (hWm.smul hEm)
  have hχB (x : Amb n) : χ x ∈ Icc 0 1 := movingDualBandBump_bounds j _
  have ha (x : Amb n) : |a x| ≤ 1 := by
    have hH₀ := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
    change |χ x*(1-sharpHighScalarCutoff (s/t^18) (v x))| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hχB x).1 (sub_nonneg.mpr hH₀.2))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hH₀.2) (hχB x).2).trans (sub_le_self _ hH₀.1)
  have hSupp : ∀ᵐ x ∂τ, x ∉ S → d x = 0 := by
    filter_upwards [h.2.2.1.2.1] with x hx hxOut
    have hxχ : χ x = 0 := by
      by_contra hnχ
      obtain ⟨hLo,hHi⟩ := movingDualBandCutoff_support hs j (Q.temporal hs hx ht htU).1 hnχ
      exact hxOut ⟨(mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j-3 ≤ j-1)) hs.le).trans hLo,
        hHi.trans (mul_le_mul_of_nonneg_right (zpow_right_mono₀ (by norm_num) (by omega : j+1 ≤ j+3)) hs.le)⟩
    simp [d,a,e,hxχ]
  have hZero : ∀ᵐ x ∂τ, W x = 0 → d x = 0 := ae_of_all _ fun x hx ↦ by
    rw [show W x = Q.weight x from rfl] at hx
    simp [d,W,dW,hx,Transport.commonGradient_zero Q hx]
  obtain ⟨hBase,_⟩ := common_fisher_base_budget Q hs
  let P x := 2*S.indicator (commonFisherBase Q) x+2*(g^2/t)*(S∩B).indicator W x
  have hPi : Integrable P τ := ((hBase.integrableOn.integrable_indicator hS).const_mul _).add
    ((hWi.integrableOn.integrable_indicator (hS.inter hB)).const_mul _)
  have hAp : Continuous (fun q : Amb n × Amb n ↦ A q.1 q.2) :=
    (h.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hF : AEStronglyMeasurable (currentFisher A d W) τ :=
    (((hAp.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hDm)).inner
      hDm).aemeasurable.div hWm.aemeasurable).aestronglyMeasurable
  have hDom₀ := common_linear_cutoff_current_point (t := t) R a e d (ae_of_all _ ha) hSupp (ae_of_all _ fun _ ↦ rfl)
  have hDom : ∀ᵐ x ∂τ, 0 ≤ currentFisher A d W x ∧ currentFisher A d W x ≤ P x := by
    filter_upwards [hDom₀,h.2.2.1.2.1] with x hx hxR
    have hx' : currentFisher A d W x ≤ S.indicator
        (fun x ↦ 2*commonFisherBase Q x+2*commonCutoffRootCost Q e x) x := hx.2
    refine ⟨hx.1,hx'.trans ?_⟩
    have hA := (h.2.2.2 x hxR).2.1
    by_cases hxS : x ∈ S
    · by_cases hxB : x ∈ B
      · simp only [P,Set.indicator_of_mem hxS,Set.indicator_of_mem (show x ∈ S∩B from ⟨hxS,hxB⟩)]
        have hE : ‖e x‖^2 ≤ g^2/t := by
          have hN : ‖e x‖ ≤ g/Real.sqrt t := by
            rw [show e x = χ x • dH x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχB x).1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hχB x).2).trans (hGH x hxR)
          have hSq := pow_le_pow_left₀ (norm_nonneg _) hN 2
          rwa [div_pow,Real.sq_sqrt ht.le] at hSq
        have hQ : ⟪A x (e x),e x⟫_ℝ ≤ ‖e x‖*‖e x‖ :=
          (real_inner_le_norm (A x (e x)) (e x)).trans
            (mul_le_mul_of_nonneg_right (((A x).le_opNorm (e x)).trans
              (mul_le_of_le_one_left (norm_nonneg (e x)) (Smoothing.admissible_norm_le hA))) (norm_nonneg (e x)))
        have hE' : ⟪A x (e x),e x⟫_ℝ ≤ g^2/t := (hQ.trans_eq (by ring)).trans hE
        unfold commonCutoffRootCost
        change 2*commonFisherBase Q x+2*(W x*⟪A x (e x),e x⟫_ℝ) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hE' (hW₀ x)]
      · have hZ : dH x = 0 := hSH x hxR hxB
        dsimp only [P]
        rw [Set.indicator_of_mem hxS,Set.indicator_of_notMem (fun h : x ∈ S∩B ↦ hxB h.2),
          Set.indicator_of_mem hxS,commonCutoffRootCost,show e x = 0 by simp [e,hZ]]
        simp
    · simp [P,Set.indicator_of_notMem hxS,Set.indicator_of_notMem (fun h : x ∈ S∩B ↦ hxS h.1)]
  have hFi := hPi.mono' hF (hDom.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hBd := integral_mono_ae hFi hPi (hDom.mono fun _ hx ↦ hx.2)
  rw [integral_add ((hBase.integrableOn.integrable_indicator hS).const_mul _)
    ((hWi.integrableOn.integrable_indicator (hS.inter hB)).const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hS,integral_indicator (hS.inter hB)] at hBd
  have hD := common_weak_current_dual R (show t ∈ Ioc 0 t from ⟨ht,le_rfl⟩)
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hDm hSupp hZero hFi
  simp only [Real.one_rpow,one_mul,mul_one] at hD
  change RankOne.DualBound t (fun x ↦ (χ x*ρ x) • A x (H x • dW x+W x • dH x))
    (Real.sqrt (16*K*(1+g^2)*(2:ℝ)^j*(J+I)))
  intro Y hY hYT
  have hE : (fun x ↦ ρ x • A x (d x)) = fun x ↦
      (χ x*ρ x) • A x (H x • dW x+W x • dH x) := by
    funext x
    simp [d,a,e,smul_add,smul_smul,mul_comm,mul_assoc]
  rw [← hE]
  apply (hD Y hY hYT).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  have hTC : Components.traceConstant C = 8*K*(2:ℝ)^j := by rw [hC]; unfold K Components.traceConstant; ring
  have hJ : 0 ≤ J := by
    unfold J
    apply mul_nonneg hs.le
    exact integral_nonneg_of_ae (ae_restrict_of_ae
      (h.2.2.1.2.1.mono fun x hx ↦ add_nonneg (hW₀ x)
        (div_nonneg ((h.2.2.2 x hx).2.1.2.2.1 _) (hW₀ x))))
  have hI : 0 ≤ I := mul_nonneg (div_nonneg hs.le ht.le) (integral_nonneg hW₀)
  rw [hTC]
  refine (mul_le_mul_of_nonneg_left hBd (by positivity)).trans ?_
  calc
    _ = 16*K*(2:ℝ)^j*(J+g^2*I) := by unfold J I; ring
    _ ≤ _ := by nlinarith only [show 0 ≤ 16*K*(2:ℝ)^j*(g^2*J+I) by positivity]

end YauGap.Geometry
