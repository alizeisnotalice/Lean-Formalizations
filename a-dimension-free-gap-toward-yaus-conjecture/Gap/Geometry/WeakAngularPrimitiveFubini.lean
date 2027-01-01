module

public import Gap.Geometry.WeakAngularGradientPairing
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Moving.SignedParetoPrimitive

/-! # Signed moving average of the actual weak gradient pairing in W20 -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Comparison YauGap.Heat
open scoped ContDiff Topology InnerProductSpace NNReal ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem physicalRotationHeatPair_measurable_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (K : TensorRotationGroup n → E →L[ℝ] E)
    (hK : Measurable (fun q : TensorRotationGroup n × E => K q.1 q.2))
    (hIso : ∀ g, Isometry (K g)) (hn : 0 < n)
    {u v : Amb n → E} (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n)) :
    Measurable (fun l => physicalRotationHeatPair K hn l u v) := by
  let U := hu.toLp u
  let V := hv.toLp v
  have hC : Measurable (fun l => physicalRotationHeatPair K hn l U V) := by
    let f : Unit → Amb n → E := fun _ => U
    let g : Unit → Amb n → E := fun _ => V
    have hF : Measurable (Function.uncurry f) := (Lp.stronglyMeasurable U).measurable.comp measurable_snd
    have hG : Measurable (Function.uncurry g) := (Lp.stronglyMeasurable V).measurable.comp measurable_snd
    exact (physicalRotationHeatPair_borel K hK hn hF hG).comp ((measurable_const (a := ())).prodMk measurable_id)
  have he (l : ℝ) : physicalRotationHeatPair K hn l U V = physicalRotationHeatPair K hn l u v := by
    unfold physicalRotationHeatPair
    rw [← weakRotationVolumePair_eq _ hK hIso _ (ae_eq_refl U) (ae_eq_refl V),
      weakRotationVolumePair_eq _ hK hIso _ hu.coeFn_toLp hv.coeFn_toLp]
  simpa only [he] using hC

theorem physicalRotationTimePair_weak_stress_gradient (hn : 0 < n)
    (h : SmoothPair ρ A) {L : ℝ} (hL : 0 ≤ L) {W : Amb n → ℝ}
    {dW u : Amb n → Amb n} (hW : VolumeHOne W dW) (hu : MemLp u 2 (round n)) :
    physicalRotationTimePair angularVectorAction hn 0 L u (angularWeakGradient ρ W dW) =
      ∫ l in Ioo 0 L,∫ x,⟪u x,gradS (stressHeatApply (weighted ρ) W l) x⟫_ℝ ∂round n := by
  have hD := (volumeHOne_mul_smooth hW h.1).2.1
  change MemLp (angularWeakGradient ρ W dW) 2 (round n) at hD
  unfold physicalRotationTimePair
  rw [← weakRotationVolumePair_eq _ angularVectorAction_continuous.measurable angularVectorAction_isometry _
    hu.coeFn_toLp hD.coeFn_toLp,weakRotationVolumePair_interval hn hL,intervalIntegral.integral_of_le hL,
    ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 L) measurableSet_Ioo] with l hl
  rw [weakRotationVolumePair_eq _ _ _ _ hu.coeFn_toLp hD.coeFn_toLp]
  exact physicalRotationHeatPair_weak_stress_gradient hn h hl.1 hW hu

set_option maxHeartbeats 800000 in
theorem stressHeat_grad_measurable_rep (hn : 0 < n) (h : SmoothPair ρ A) {W : Amb n → ℝ}
    (hW : Measurable W) (hWi : Integrable W (weighted ρ)) :
    ∃ H : ℝ × Amb n → Amb n, Measurable H ∧
      ∀ (l : ℝ) (x : Amb n), 0 < l → H (l,x) = gradS (stressHeatApply (weighted ρ) W l) x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := h.2.2.1.1
  let U := {q : (ℝ × Amb n) × Amb n | 0 < q.1.1}
  let P (q : (ℝ × Amb n) × Amb n) := (q.1.2,(q.1.1,q.2))
  let K (q : (ℝ × Amb n) × Amb n) := roundGradKernel (kernel n q.1.1) (q.1.2,q.2)
  have hU : MeasurableSet U :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
  have hP : Continuous P := by unfold P; fun_prop
  have hPU : MapsTo P U (spatialHeatDomain n) := fun q hq => ⟨mem_univ _,hq,mem_univ _⟩
  have hK : ContinuousOn K U := by
    change ContinuousOn ((fun (q : Amb n × (ℝ × Amb n)) =>
      roundGradKernel (kernel n q.2.1) (q.1,q.2.2)) ∘ P) U
    exact (kernel_spatial_grad_smooth hn).continuousOn.comp hP.continuousOn hPU
  let K₀ := U.piecewise K (fun _ => 0)
  have hK₀ : Measurable K₀ := hK.measurable_piecewise continuous_const.continuousOn hU
  let H (q : ℝ × Amb n) := ∫ y,W y • K₀ (q,y) ∂τ
  have hm : Measurable (fun q : (ℝ × Amb n) × Amb n => W q.2 • K₀ q) :=
    (hW.comp measurable_snd).smul hK₀
  have hH : StronglyMeasurable H := hm.stronglyMeasurable.integral_prod_right' (ν := τ)
  refine ⟨H,hH.measurable,?_⟩
  intro l x hl
  have he := heat_grad_under_weight hn h hl hWi x
  change H (l,x) = gradS (stressHeatApply τ W l) x
  rw [he]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change W y • K₀ ((l,x),y) = W y • K ((l,x),y)
  rw [show K₀ ((l,x),y) = K ((l,x),y) from piecewise_eq_of_mem U K (fun _ => 0) hl]

set_option maxHeartbeats 1700000 in
theorem physicalRotationTimePair_moving_stress_gradient (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {W : Amb n → ℝ} {dW u : Amb n → Amb n} (hW : VolumeHOne W dW) (hWc : Charge W)
    (hu : MemLp u 2 (round n)) :
    (∫ z in Ioi (1:ℝ), (96/z^97)*physicalRotationTimePair angularVectorAction hn 0
      (min (z*t) L) u (angularWeakGradient ρ W dW)) =
      ∫ x,⟪u x,stressHeatPrimitiveGradient (weighted ρ) W t L x⟫_ℝ ∂round n := by
  let τ := weighted ρ
  let μ := round n
  let I := Ioo (0:ℝ) L
  let ν := volume.restrict I
  let G (l : ℝ) := gradS (stressHeatApply τ W l)
  let k := timeKernel t
  let D := angularWeakGradient ρ W dW
  let f (l : ℝ) := physicalRotationHeatPair angularVectorAction hn l u D
  let : IsProbabilityMeasure τ := h.2.2.1.1
  obtain ⟨M₀,hM₀⟩ := hWc.bdd
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hWT₀ : 0 ≤ᵐ[τ] W := h.2.2.1.2.1.mono hWc.pos
  have hWTB : ∀ᵐ x ∂τ, W x ≤ M := h.2.2.1.2.1.mono fun x hx =>
    (le_abs_self _).trans ((hM₀ x hx).trans (le_max_left _ _))
  have hWT : MemLp W 2 τ := MemLp.of_bound hWc.meas.aestronglyMeasurable M
    (h.2.2.1.2.1.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hM₀ x hx).trans (le_max_left _ _))
  have hW₁ : Integrable W τ := hWT.integrable (by norm_num)
  have hd : MemLp D 2 μ := (volumeHOne_mul_smooth hW h.1).2.1
  have hf : Measurable f := physicalRotationHeatPair_measurable_time angularVectorAction
    angularVectorAction_continuous.measurable angularVectorAction_isometry hn hu hd
  have hfI : IntegrableOn f I := by
    have hJ := weakRotationVolumePair_interval_integrable hn hL.le angularVectorAction
      angularVectorAction_continuous.measurable angularVectorAction_isometry (hu.toLp u) (hd.toLp D)
    have he (l : ℝ) : f l = weakRotationVolumePair angularVectorAction
        angularVectorAction_continuous.measurable angularVectorAction_isometry (tensorHeatLaw n hn l.toNNReal)
        (hu.toLp u) (hd.toLp D) :=
      (weakRotationVolumePair_eq _ _ _ _ hu.coeFn_toLp hd.coeFn_toLp).symm
    rw [show f = _ from funext he]
    have hI' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hJ
    exact hI'.mono_set Ioo_subset_Ioc_self
  have hSwap (l : ℝ) (hl : 0 < l) : f l = ∫ x,⟪u x,G l x⟫_ℝ ∂μ :=
    physicalRotationHeatPair_weak_stress_gradient hn h hl hW hu
  have hPair (z : ℝ) (hz : 1 < z) :
      physicalRotationTimePair angularVectorAction hn 0 (min (z*t) L) u D =
        ∫ l in Ioo 0 (min (z*t) L),f l := by
    rw [physicalRotationTimePair_weak_stress_gradient hn h (le_min (mul_nonneg (by linarith) ht.le) hL.le) hW hu]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun l hl => (hSwap l hl.1).symm
  rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz => congrArg (fun q => (96/z^97)*q) (hPair z hz)),
    movingPareto_signed_primitive ht hf hfI]
  let C := M*p.upper
  let D₁ l := C*l^(-(1/2:ℝ))
  have hBd (l : ℝ) (hl : l ∈ I) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖k l • G l x‖ ≤ D₁ l := by
    have hk : k l ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one
      (pow_nonneg (div_nonneg ht.le hl.1.le) _), min_le_left _ _⟩
    rw [norm_smul,Real.norm_of_nonneg hk.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hk.2).trans ?_
    have hB := (stressHeatApply_bounded_positive hn p h hW₁ hM hWT₀ hWTB hl.1 hx).2.2
    simpa only [D₁,C,Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv] using hB
  have hiD : Integrable D₁ ν :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr (by norm_num)).const_mul _
  let H (q : ℝ × Amb n) := G q.1 q.2
  obtain ⟨H₀,hH₀,hH₀g⟩ := stressHeat_grad_measurable_rep hn h hWc.meas hW₁
  have hDom : Integrable (fun q : ℝ × Amb n => D₁ q.1*‖u q.2‖) (ν.prod μ) :=
    hiD.mul_prod (hu.integrable (by norm_num)).norm
  have hI : Integrable (fun q : ℝ × Amb n => ⟪u q.2,k q.1 • H q⟫_ℝ) (ν.prod μ) := by
    have hSupp : ∀ᵐ q ∂ν.prod μ, (q : ℝ × Amb n) ∈ I ×ˢ (univ : Set (Amb n)) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => ae_of_all _ fun _ => ⟨hx,mem_univ _⟩)
    have hHm : AEStronglyMeasurable H (ν.prod μ) := by
      exact hH₀.aestronglyMeasurable.congr (hSupp.mono fun q hq => hH₀g q.1 q.2 hq.1.1)
    have hk : Measurable (fun q : ℝ × Amb n => k q.1) := by unfold k timeKernel; fun_prop
    have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Amb n → Amb n) (ν.prod μ) μ :=
      Measure.quasiMeasurePreserving_snd
    have huM := hu.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
    refine hDom.mono' (huM.inner (hk.aestronglyMeasurable.smul hHm)) ?_
    filter_upwards [hSupp,hsnd.ae (round_support n)] with q hq hx
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hBd q.1 hq.1 q.2 hx)
      (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hT : (∫ l in I,k l*f l) = ∫ l,∫ x,⟪u x,k l • G l x⟫_ℝ ∂μ ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioo] with l hl
    rw [hSwap l hl.1,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (real_inner_smul_right _ _ _).symm)
  rw [hT,integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  let R := innerSL ℝ (u x)
  exact R.integral_comp_comm (stressHeatPrimitive_gradient_integrable hn p h hW₁ hWT
    hM hWT₀ hWTB ht hL hx)

end YauGap.Geometry
