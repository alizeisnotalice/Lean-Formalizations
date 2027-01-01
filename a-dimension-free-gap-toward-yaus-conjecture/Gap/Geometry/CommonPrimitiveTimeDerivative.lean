module

public import Gap.Geometry.CommonScaleGradientTime
public import Gap.Geometry.CommonPrimitiveGradientBound
public import Gap.Moving.MovingBivector

/-! # The actual common primitive time derivatives used in (W19) -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct

namespace YauGap.Geometry

private theorem time_primitive_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} {t U : ℝ} (ht : 0 < t) (htU : t < U)
    (hI : IntegrableOn F (Ioo 0 t)) (hF : ∀ l ∈ Ioo 0 U, ContinuousAt F l) :
    HasDerivAt (fun r => ∫ l in Ioo 0 r,F l) (F t) t := by
  have hI' : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (by
      change Integrable F (volume.restrict (Ioc 0 t))
      rwa [← restrict_Ioo_eq_restrict_Ioc])
  have hd := intervalIntegral.integral_hasDerivAt_right hI'
    (ContinuousAt.stronglyMeasurableAtFilter (s := Ioo 0 U) isOpen_Ioo hF t ⟨ht,htU⟩) (hF t ⟨ht,htU⟩)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [intervalIntegral.integral_of_le hr.le,restrict_Ioo_eq_restrict_Ioc]

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_primitive_hasDerivAt (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (fun r => scalePrimitive S.scale r x) (S.scale t x/t) t ∧
      HasDerivAt (fun r => scalePrimitiveGradient S.scale r x) (t⁻¹ • gradS (S.scale t) x) t := by
  have htU' : t < S.U := by linarith only [ht,htU]
  refine ⟨?_,?_⟩
  · exact time_primitive_derivative ht htU' (actual_common_primitive_bounds S hs ht htU hx).1
      (fun l hl => (S.scale_hasDerivAt hs hx hl.1 hl.2).continuousAt.div continuousAt_id hl.1.ne')
  · obtain ⟨D,hD,hB⟩ := actual_common_primitive_gradient_initial_bound S hs ht htU
    exact time_primitive_derivative ht htU' (hB t ⟨ht,le_rfl⟩ x hx).1
      (fun l hl => (continuousAt_id.inv₀ hl.1.ne').smul
        (actual_common_scale_gradient_continuousAt S hs hl.1 hl.2 x))

theorem actual_common_primitive_log_derivatives (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (e : Amb n ⊗[ℝ] Amb n) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    HasDerivAt (fun r => S.scale (Real.exp r) x)
      (96*(S.scale t x-saturatedScale s S.U heatCutoff S.density t x)) (Real.log t) ∧
    HasDerivAt (fun r => scalePrimitive S.scale (Real.exp r) x) (S.scale t x) (Real.log t) ∧
    HasDerivAt (fun r => L (scalePrimitiveGradient S.scale (Real.exp r) x))
      (L (gradS (S.scale t) x)) (Real.log t) := by
  intro L
  have htU' : t < S.U := by linarith only [ht,htU]
  have he := Real.hasDerivAt_exp (Real.log t)
  have hE : Real.exp (Real.log t) = t := Real.exp_log ht
  have hV := actual_common_primitive_hasDerivAt S hs ht htU hx
  refine ⟨?_,?_,?_⟩
  · have hd := S.scale_hasDerivAt hs hx ht htU'
    have h := (hE.symm ▸ hd).comp (Real.log t) he
    rw [hE,div_mul_cancel₀ _ ht.ne'] at h
    exact h
  · have h := (hE.symm ▸ hV.1).comp (Real.log t) he
    rw [hE,div_mul_cancel₀ _ ht.ne'] at h
    exact h
  · have hd := L.hasFDerivAt.comp_hasDerivAt t hV.2
    have h := (hE.symm ▸ hd).scomp (Real.log t) he
    rw [hE,L.map_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at h
    exact h

end YauGap.Geometry
