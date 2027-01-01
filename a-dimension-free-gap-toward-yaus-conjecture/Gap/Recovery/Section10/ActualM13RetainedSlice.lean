module
public import Gap.Recovery.Section10.ActualM13PrimitiveBorel
public import Gap.Recovery.Section10.ActualM13StressQuad

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter
open scoped ENNReal NNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1000000 in
/-- The retained stress primitive energy is controlled by the full
intrinsic stress and the same high-source primitive on the actual band. -/
theorem actual_m13_retained_slice (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η t : ℝ} (B : Transport.Range Q c C T) (hη : η ∈ Ioc 0 1)
    (ht : t ∈ Ioc 0 T) {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hWL : W =ᵐ[weighted ρ] Q.weight)
    {U V : Amb n → Amb n} (hU : Measurable U) (hV : Measurable V)
    (hUE : ∀x,U x = stressHeatPrimitiveGradient (weighted ρ) Q.weight t (η*t) x)
    (hVE : ∀x,V x = stressHeatPrimitiveGradient (weighted ρ) (commonOmittedWeight Q t) t (η*t) x) :
    let τ := weighted ρ
    let R x := stressHeatPrimitiveGradient τ (commonRetainedWeight Q W t) t (η*t) x
    (∫⁻ x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (R x),R x⟫_ℝ) ∂τ) ≤
      2*(∫⁻x,ENNReal.ofReal (F t x*⟪A x (U x),U x⟫_ℝ) ∂Q.law)+
      2*(∫⁻x in centralBand c C s Q.scale t,ENNReal.ofReal (‖V x‖^2) ∂Q.law) := by
  intro τ R
  let X x := ENNReal.ofReal (F t x*⟪A x (U x),U x⟫_ℝ)
  let Y x := ENNReal.ofReal (F t x*‖V x‖^2)
  let Z x := ENNReal.ofReal (F t x*⟪A x (U x-V x),U x-V x⟫_ℝ)
  have hC : Continuous (fun z:End n×Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hAm : Measurable A := pair.2.1.continuous.measurable
  have hFm := (m.mask t ht).meas
  have hX : Measurable X := (hFm.mul ((hC.measurable.comp (hAm.prodMk hU)).inner hU)).ennreal_ofReal
  have hY : Measurable Y := (hFm.mul (hV.norm.pow_const _)).ennreal_ofReal
  have hUV := hU.sub hV
  have hZ : Measurable Z := (hFm.mul ((hC.measurable.comp (hAm.prodMk hUV)).inner hUV)).ennreal_ofReal
  have hRW : commonRetainedWeight Q W t =ᵐ[τ] commonRetainedWeight Q Q.weight t := by
    filter_upwards [hWL] with x hx
    unfold commonRetainedWeight
    rw [hx]
  have hR (x:Amb n)(hx:‖x‖=Real.sqrt n): R x = U x-V x := by
    have h := common_retained_omitted_primitive_gradient hn Q B.hs ht.1 (B.time ht).1 (mul_pos hη.1 ht.1) hx
    unfold R
    rw [stressHeatPrimitiveGradient_congr hRW, hUE,hVE]
    rw [h]; abel
  have hL : (∫⁻ x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (R x),R x⟫_ℝ) ∂τ) =
      ∫⁻x,Z x ∂Q.law := by
    calc
      _ = ∫⁻x,ENNReal.ofReal (Q.weight x)*Z x ∂τ := by
        apply lintegral_congr_ae
        filter_upwards [pair.2.2.1.2.1] with x hx
        unfold Z
        rw [hR x hx,mul_assoc,ENNReal.ofReal_mul ((Q.weight_bounded B.hs.le).1 x)]
      _ = _ := by
        unfold CommonPhysicalSources.law
        rw [lintegral_withDensity_eq_lintegral_mul₀ ((Q.weight_bounded B.hs.le).2.1.aemeasurable.ennreal_ofReal) hZ.aemeasurable]
        rfl
  rw [hL]
  have hμ : ∀ᵐx∂Q.law,‖x‖=Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hZY : ∀ᵐx∂Q.law,Z x ≤ 2*X x+2*Y x := by
    filter_upwards [hμ] with x hx
    have hP := (pair.2.2.2 x hx).2.1
    have hP0 := (m.mask t ht).pos x hx
    have hq := stress_difference_quad_le hP.2.1 hP.2.2.1 (U x) (V x)
    have h := (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hP.2.2.2.1 _)) (by norm_num))) hP0)
    have he : F t x*(2*(⟪A x (U x),U x⟫_ℝ+‖V x‖^2)) =
        2*(F t x*⟪A x (U x),U x⟫_ℝ)+2*(F t x*‖V x‖^2) := by ring
    rw [he] at h
    unfold Z X Y
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity [hP.2.2.1 (U x)]) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      norm_num)
  have hYB : (∫⁻x,Y x∂Q.law) ≤
      ∫⁻x in centralBand c C s Q.scale t,ENNReal.ofReal (‖V x‖^2) ∂Q.law := by
    have hv : Measurable (Q.scale t) := slice_measurable (Q.scale_joint_measurable B.hs.le) t
    have hb : MeasurableSet (centralBand c C s Q.scale t) :=
      (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
    rw [←lintegral_indicator hb]
    apply lintegral_mono_ae
    filter_upwards [hμ] with x hx
    by_cases hxB : x ∈ centralBand c C s Q.scale t
    · rw [indicator_of_mem hxB]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) ((m.mask t ht).sup x hx))
    · rw [indicator_of_notMem hxB]
      simp [Y,(m.mask t ht).van x hx hxB]
  refine (lintegral_mono_ae hZY).trans ?_
  rw [lintegral_add_left (hX.const_mul _),lintegral_const_mul _ hX,lintegral_const_mul _ hY]
  exact add_le_add le_rfl (mul_le_mul' le_rfl hYB)

end YauGap.Recovery
