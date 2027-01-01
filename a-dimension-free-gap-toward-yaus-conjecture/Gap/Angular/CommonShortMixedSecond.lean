module

public import Gap.Angular.VariablePrimitiveGradientBorel
public import Gap.Angular.CommonShortCutoffBudget
public import Gap.Angular.CommonShortCurvature

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal NNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Transport

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1700000 in
/-- The true second mixed gradient term for a short fraction has a
jointly Borel representative and the physical W17 budget. -/
theorem common_short_second_mixed_budget (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) (hT₁ : T ≤ 1) (hCut : 2*cutoffTime T ≤ Q.U)
    (hN : (10^9 : ℝ)*9 ≤ -Real.log T) (hLog : Real.log C ≤ 3*(-Real.log T))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    (K : ι → ℝ) (hK : ∀ i ∈ Q.indices, ‖weightedH2Value p (Q.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ Q.indices, (∫ x,⟪A x (roundH2Gradient (Q.component i).u x),roundH2Gradient (Q.component i).u x⟫_ℝ
      ∂weighted ρ) ≤ 9*K i)
    {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : ∀ t ∈ Ioc 0 T, L t ∈ Ioc 0 (cutoffTime t)) :
    ∃ J : ℝ → ℝ, Measurable J ∧
      (∀ t ∈ Ioc 0 T, J t =
        ∫ x,⟪commonRetainedJet Q t x,A x (stressHeatPrimitiveGradient (weighted ρ) (W*F t) t (L t) x)⟫_ℝ ∂weighted ρ) ∧
      Integrable (fun t ↦ |J t|) (logTime T) ∧
      (∫ t,|J t| ∂logTime T) ≤ commonPositivePrimitiveConstant c C*s*commonStressVariationBudget Q K+
        commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget Q K/3 := by
  classical
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let G t := W*F t
  have hGm : Measurable (Function.uncurry G) := (hW.meas.comp measurable_snd).mul m.meas
  obtain ⟨M,hM⟩ := hW.bdd
  have hM₀ : 0 ≤ max 0 M := le_max_left 0 M
  have hGL (t : ℝ) (ht : t ∈ Ioc 0 T) : MemLp (G t) 2 τ := by
    have hMeas := hGm.comp (measurable_const.prodMk measurable_id : Measurable (fun x : Amb n ↦ (t,x)))
    refine MemLp.of_bound hMeas.aestronglyMeasurable (max 0 M) ?_
    filter_upwards [pair.2.2.1.2.1] with x hx
    change ‖W x*F t x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg ((m.mask t ht).pos x hx),Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((m.mask t ht).sup x hx)).trans
      ((hM x hx).trans (le_max_right _ _))
  let g t : Lp ℝ 2 τ := if ht : t ∈ Ioc 0 T then (hGL t ht).toLp (G t) else 0
  have hGe (t : ℝ) (ht : t ∈ Ioc 0 T) : g t =ᵐ[τ] G t := by
    dsimp only [g]
    rw [dite_eq_left ht]
    exact (hGL t ht).coeFn_toLp
  have hGLaw (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (τ.withDensity fun x ↦ ENNReal.ofReal (g t x)) ≤ Q.law.restrict (centralBand c C s Q.scale t) := by
    rw [withDensity_congr_ae ((hGe t ht).mono fun x hx ↦ congrArg ENNReal.ofReal hx)]
    exact (raw_mul (rho_charge p pair) (hW.mul (m.mask t ht).charge).meas).symm.trans_le
      (common_short_masked_source_le Q B (m.mask t ht) hW hLaw)
  have hG₀ (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 ≤ᵐ[τ] (g t : Amb n → ℝ) := by
    filter_upwards [hGe t ht,pair.2.2.1.2.1] with x hx hxR
    rw [hx]
    exact mul_nonneg (hW.pos x hxR) ((m.mask t ht).pos x hxR)
  have hG₁ (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᵐ x ∂τ, g t x ≤ max 0 M := by
    filter_upwards [hGe t ht,pair.2.2.1.2.1] with x hx hxR
    rw [hx]
    exact (mul_le_of_le_one_right (hW.pos x hxR) ((m.mask t ht).sup x hxR)).trans
      ((le_abs_self _).trans ((hM x hxR).trans (le_max_right _ _)))
  have hAbs := actual_common_short_cutoff_energy_log_budget Q B.hs B.hc B.hcc B.hT hT₁ B.hU
    B.small hCut hN hLog hD K hK hE hM₀ g L
    ((ae_time T).mono hL) ((ae_time T).mono fun t ht ↦ ⟨hG₀ t ht,hG₁ t ht,hGLaw t ht⟩)
  obtain ⟨J,hJ,hJE⟩ := variable_stress_primitive_gradient_borel hn pair hGm L hLm
    (fun t ht ↦ (hGL t ht).integrable (by norm_num))
  obtain ⟨U,dU,hU,hdU,hUE⟩ := actual_common_high_cutoff_borel Q B.hs
  let dw := commonGradient Q
  have hdw : AEMeasurable dw τ := (commonGradient_integrable Q B.hs.le).aemeasurable
  let D₀ := hdw.mk dw
  let V (z : ℝ×Amb n) := U z.1 z.2 • D₀ z.2+W z.2 • dU z.1 z.2
  let P (z : ℝ×Amb n) := ⟪V z,A z.2 (J z)⟫_ℝ
  have hV : Measurable V := (hU.smul (hdw.measurable_mk.comp measurable_snd)).add
    ((hW.meas.comp measurable_snd).smul hdU)
  have hAct : Continuous (fun z : End n × Amb n ↦ z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hA : Measurable (fun z : ℝ×Amb n ↦ A z.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hP : Measurable P := hV.inner (hAct.measurable.comp (hA.prodMk hJ))
  let J₂ t := ∫ x,P (t,x) ∂τ
  have hJ₂m : Measurable J₂ := hP.stronglyMeasurable.integral_prod_right'.measurable
  have hQ (t : ℝ) (ht : t ∈ Ioc 0 T) : J₂ t =
      ∫ x,⟪commonRetainedJet Q t x,A x (stressHeatPrimitiveGradient τ (G t) t (L t) x)⟫_ℝ ∂τ := by
    unfold J₂
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1,hdw.ae_eq_mk,hWL] with x hx hdx hw
    have hStrip : t ∈ Ioo 0 Q.U := ⟨ht.1,by linarith only [ht.1,ht.2,B.hU]⟩
    obtain ⟨hV₀,hdV₀⟩ := hUE _ hStrip _ hx
    change dw x = D₀ x at hdx
    unfold P V commonRetainedJet
    dsimp only [Prod.fst,Prod.snd]
    rw [hV₀,hdV₀,hJE _ ht x,← hdx,hw]
  have hSame (t : ℝ) (ht : t ∈ Ioc 0 T) : J₂ t = actualCommonShortCutoffEnergy Q (g t) t (L t) := by
    rw [hQ t ht]
    unfold actualCommonShortCutoffEnergy commonRetainedJet
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      have he : stressHeatPrimitiveGradient (weighted ρ) (g t : Amb n → ℝ) t (L t) x =
          stressHeatPrimitiveGradient τ (G t) t (L t) x :=
        stressHeatPrimitiveGradient_congr (hGe t ht) t (L t) x
      dsimp only
      rw [he]
  let R := commonPositivePrimitiveConstant c C*s*commonStressVariationBudget Q K+
    commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget Q K/3
  have hJ₂B : (∫⁻ t,ENNReal.ofReal |J₂ t| ∂logTime T) ≤ ENNReal.ofReal R := by
    rw [lintegral_congr_ae ((ae_time T).mono fun t ht ↦ congrArg (fun x : ℝ ↦ ENNReal.ofReal |x|) (hSame t ht))]
    exact hAbs
  have hJ₂I : Integrable (fun t ↦ |J₂ t|) (logTime T) := by
    refine ⟨(continuous_abs.measurable.comp hJ₂m).aestronglyMeasurable,?_⟩
    change (∫⁻ t,‖|J₂ t|‖ₑ ∂logTime T) < ⊤
    simpa only [Real.eNorm_eq_ofReal_abs,abs_abs] using hJ₂B.trans_lt ENNReal.ofReal_lt_top
  have hR : 0 ≤ R := by
    have h₁ := commonStressSource_variation Q B.hs K hK hE
    have h₀ : 0 ≤ commonStressVariationBudget Q K := (integral_nonneg fun _ ↦ abs_nonneg _).trans h₁
    have hO := commonGaussianOccupationConstant_nonneg B.hc B.hcc
    have hC := commonCutoffErrorConstant_nonneg (B.hc.trans_le B.hcc) D.coe_nonneg
    have hK₀ := commonWeightEnergyBudget_nonneg Q K hK
    have := B.hs
    have := B.hc.trans_le B.hcc
    unfold R commonPositivePrimitiveConstant
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hJ₂I (ae_of_all _ fun _ ↦ abs_nonneg _)] at hJ₂B
  exact ⟨J₂,hJ₂m,hQ,hJ₂I,(ENNReal.ofReal_le_ofReal_iff hR).mp hJ₂B⟩

end YauGap.Geometry
