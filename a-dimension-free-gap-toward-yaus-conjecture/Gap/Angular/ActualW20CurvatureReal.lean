module

public import Gap.Angular.AngularParetoBoundary
public import Gap.Angular.RetainedChargeBorel
public import Gap.Moving.ActualAngularCurvatureBudget
public import Gap.Moving.LogDoubleAbsolute

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem physicalRotationHeatPair_congr_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : TensorRotationGroup n → E →L[ℝ] E) (hn : 0 < n) (l : ℝ)
    {U V V' : Amb n → E} (hV : V =ᵐ[round n] V') :
    physicalRotationHeatPair K hn l U V = physicalRotationHeatPair K hn l U V' := by
  unfold physicalRotationHeatPair
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  apply integral_congr_ae
  exact ((measurePreserving_unitary_round g).quasiMeasurePreserving.ae_eq_comp hV).mono
    fun x hx => congrArg (fun z => ⟪U x,K g z⟫_ℝ) hx

theorem actualAngularCurvature_congr_right (hn : 0 < n) (l : ℝ) (G : Amb n → ℝ)
    {H H' : Amb n → ℝ} (hH : H =ᵐ[round n] H') :
    actualAngularCurvature (ρ := ρ) (A := A) hn l G H = actualAngularCurvature (ρ := ρ) (A := A) hn l G H' := by
  let U x := tensorCoordinates (normalChargeTensor ρ A G x)
  let V x := tensorCoordinates (normalChargeTensor ρ A H x)
  let V' x := tensorCoordinates (normalChargeTensor ρ A H' x)
  have hV : V =ᵐ[round n] V' := hH.mono fun x hx => by simp only [V,V',normalChargeTensor,hx]
  have hT := physicalRotationHeatPair_congr_right angularTensorAction hn l (U := U) hV
  have hS := physicalRotationHeatPair_congr_right angularScalarAction hn l
    (U := ρ*G) ((EventuallyEq.refl _ ρ).mul hH)
  unfold actualAngularCurvature
  change ((n:ℝ)+1)/n*(physicalRotationHeatPair angularTensorAction hn l U V-_) =
    ((n:ℝ)+1)/n*(physicalRotationHeatPair angularTensorAction hn l U V'-_)
  rw [hT,hS]

set_option maxHeartbeats 950000 in
/-- Physical curvature pairing for joint Borel moving charges. -/
theorem actualAngularCurvature_borel {X : Type*} [MeasurableSpace X]
    (hn : 0 < n) (pair : SmoothPair ρ A)
    {G H : X → Amb n → ℝ} (hG : Measurable (Function.uncurry G)) (hH : Measurable (Function.uncurry H)) :
    Measurable (fun q : X × ℝ => actualAngularCurvature (ρ := ρ) (A := A) hn q.2 (G q.1) (H q.1)) := by
  let d : X → Amb n → Amb n := fun _ _ => 0
  have hd : Measurable (Function.uncurry d) := measurable_const
  obtain ⟨hGs,_,hGt,_,_⟩ := physical_angular_sources_borel pair hG hd
  obtain ⟨hHs,_,hHt,_,_⟩ := physical_angular_sources_borel pair hH hd
  let Gs y := ρ*G y
  let Hs y := ρ*H y
  let Gt y x := tensorCoordinates (normalChargeTensor ρ A (G y) x)
  let Ht y x := tensorCoordinates (normalChargeTensor ρ A (H y) x)
  have hS := physicalRotationHeatPair_borel (u := Gs) (v := Hs) _ angularScalarAction_continuous.measurable hn hGs hHs
  have hT := physicalRotationHeatPair_borel (u := Gt) (v := Ht) _ angularTensorAction_continuous.measurable hn hGt hHt
  exact (hT.sub (hS.div_const _)).const_mul _

set_option maxHeartbeats 1100000 in
/-- Real logarithmic integrability and budget of the physical W20
curvature term, with the exact weak retained charge. -/
theorem actual_W20_curvature_real {W : Amb n → ℝ}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {D : ℝ} {F : ℝ → Amb n → ℝ}
    (hD : 0 ≤ D) (hW : Charge W) (hLaw : raw (ρ*W) = B.law) (m : MovingMask B D F) :
    let H t x := (1-sharpHighMovingCutoff s t (B.scale t) x)*W x
    let I w := ∫ l in Ioo 0 (cutoffTime (Real.exp w)),timeKernel (Real.exp w) l*
      actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H (Real.exp w))
    let O := Iic (Real.log T)
    IntegrableOn I O ∧ (∫ w in O,|I w|) ≤ D*((96/94:ℝ)*bandLogTimeConstant c C*s)*((raw (ρ*W)) univ).toReal := by
  let H t x := (1-sharpHighMovingCutoff s t (B.scale t) x)*W x
  let O := Iic (Real.log T)
  let μ := volume.restrict O
  let J w := Ioo (0:ℝ) (cutoffTime (Real.exp w))
  let I w := ∫ l in J w,timeKernel (Real.exp w) l*
    actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H (Real.exp w))
  let C₀ := D*((96/94:ℝ)*bandLogTimeConstant c C*s)*((raw (ρ*W)) univ).toReal
  have hC₁ : 0 ≤ bandLogTimeConstant c C := by
    have hC := B.Cpos
    have hRatio : 0 ≤ Real.log (C/c) := Real.log_nonneg ((one_le_div B.hc).mpr B.hcc)
    have hL₂ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
    have hr : 0 < bandHeatExponent := by norm_num [bandHeatExponent]
    have he : Real.exp (-bandHeatExponent/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hr])
    unfold bandLogTimeConstant bandOccupationConstant bandHeatConstant
    positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; have := B.hs; positivity
  obtain ⟨H₀,hH₀m,hH₀⟩ := actual_retained_charge_borel B hW
  have hRet (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H₀ t x ≤ W x := by
    have hχ := sharpHighScalarCutoff_mem_Icc (s/t^18) (B.scale t x)
    rw [(hH₀ t ht).2 x hx]
    exact mul_le_of_le_one_left (hW.pos x hx) (sub_le_self _ hχ.1)
  let f w l := (J w).indicator (fun l => timeKernel (Real.exp w) l*
    actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H (Real.exp w))) l
  let S := {q : ℝ × ℝ | q.2 ∈ J q.1}
  let f₀ q := S.indicator (fun q : ℝ × ℝ => timeKernel (Real.exp q.1) q.2*
    actualAngularCurvature (ρ := ρ) (A := A) hn q.2 (W*F (Real.exp q.1)) (H₀ (Real.exp q.1))) q
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((Real.measurable_exp.comp measurable_fst).pow_const (11/12:ℝ)))
  have hF : Measurable (Function.uncurry (fun t => W*F t)) := (hW.meas.comp measurable_snd).mul m.hm
  have hPhys := (actualAngularCurvature_borel hn pair hF hH₀m).comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hT : Measurable (fun q : ℝ × ℝ => timeKernel (Real.exp q.1) q.2) := by unfold timeKernel; fun_prop
  have hf₀ : Measurable f₀ := (hT.mul hPhys).indicator hS
  have hEq : ∀ᵐ w ∂μ, ∀ᵐ l ∂(volume : Measure ℝ), f₀ (w,l) = f w l := by
    filter_upwards [ae_restrict_mem (s := O) measurableSet_Iic] with w hw
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    have hH : H₀ (Real.exp w) =ᵐ[round n] H (Real.exp w) := (round_support n).mono ((hH₀ _ ht).2)
    refine ae_of_all _ fun l => ?_
    unfold f f₀
    by_cases hl : l ∈ J w
    · rw [indicator_of_mem hl,indicator_of_mem (show (w,l) ∈ S from hl),
        actualAngularCurvature_congr_right hn l _ hH]
    · rw [indicator_of_notMem hl,indicator_of_notMem (show (w,l) ∉ S from hl)]
  have hBd := actual_angular_curvature_log_budget B hD hW hLaw m
    (fun t ht => (hH₀ t ht).1) hRet
  have hAbs (w : ℝ) : (fun l => ENNReal.ofReal |f w l|) =
      (J w).indicator (fun l => ENNReal.ofReal (timeKernel (Real.exp w) l*
        |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H (Real.exp w))|)) := by
    funext l
    by_cases hl : l ∈ J w
    · unfold f
      rw [indicator_of_mem hl,indicator_of_mem hl,abs_mul,
        abs_of_nonneg (show 0 ≤ timeKernel (Real.exp w) l from
          le_min zero_le_one (pow_nonneg (div_nonneg (Real.exp_nonneg _) hl.1.le) _))]
    · unfold f
      rw [indicator_of_notMem hl,indicator_of_notMem hl,abs_zero,ENNReal.ofReal_zero]
  have hLin : (∫⁻ w,∫⁻ l,ENNReal.ofReal |f w l| ∂volume ∂μ) ≤ ENNReal.ofReal C₀ := by
    have hEqI (w : ℝ) (hw : w ∈ O) :
        (∫⁻ l,ENNReal.ofReal |f w l|) =
        ∫⁻ l in J w, ENNReal.ofReal (timeKernel (Real.exp w) l*
          |actualAngularCurvature (ρ := ρ) (A := A) hn l (W*F (Real.exp w)) (H₀ (Real.exp w))|) := by
      rw [hAbs w,lintegral_indicator measurableSet_Ioo]
      have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
      have hH := (round_support n).mono ((hH₀ _ ht).2)
      exact lintegral_congr (fun l => by rw [actualAngularCurvature_congr_right hn l _ hH])
    have hwA : ∀ᵐ w ∂μ, w ∈ O := ae_restrict_mem measurableSet_Iic
    have he := lintegral_congr_ae (hwA.mono hEqI)
    have hFμ : ((raw (ρ*W)) univ) ≠ ⊤ := ((rho_charge B.p pair).mul hW).finite.measure_univ_lt_top.ne
    have hprec : ENNReal.ofReal C₀ = ENNReal.ofReal D*ENNReal.ofReal ((96/94:ℝ)*bandLogTimeConstant c C*s)*(raw (ρ*W)) univ := by
      unfold C₀
      rw [ENNReal.ofReal_mul (by have := B.hs; positivity),ENNReal.ofReal_mul hD,ENNReal.ofReal_toReal hFμ]
    exact he.trans_le (hprec.symm ▸ hBd)
  obtain ⟨_,hI,hAbsI⟩ := logDouble_absolute hf₀ hEq hC₀ hLin
  have he (w : ℝ) : (∫ l,f w l) = I w := integral_indicator measurableSet_Ioo
  change Integrable I μ ∧ (∫ w,|I w| ∂μ) ≤ C₀
  simpa only [he] using And.intro hI hAbsI

end YauGap.Geometry
