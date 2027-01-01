module

public import Gap.Angular.CommonShortProjectedWhole
public import Gap.Endpoint.TransferScoreSplit

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal YauGap.Moving

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_short_primitive_tangent (Q : CommonPhysicalSources hn p pair s ι) (hs:0<s)
    {t h:ℝ}(ht:0<t)(hh:h∈Ioc 0 1){x:Amb n}(hx:‖x‖=Real.sqrt n) :
    ⟪stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x,x⟫_ℝ=0:=by
  let F:=fun l=>gradS (stressHeatApply (weighted ρ) Q.weight l) x
  have hI:IntegrableOn F (Ioo 0 (h*t)):=(common_short_gradient_integrable Q hs ht hx).mono_set
    (Ioo_subset_Ioo_right (mul_le_of_le_one_left ht.le hh.2))
  have he:stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x=∫ l in Ioo 0 (h*t),F l:=by
    unfold stressHeatPrimitiveGradient
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo 0 (h*t)) measurableSet_Ioo] with l hl
    rw [timeKernel_eq_one hl.1 (hl.2.le.trans (mul_le_of_le_one_left ht.le hh.2)),one_smul]
  rw [he,real_inner_comm]
  change innerSL ℝ x (∫ l in Ioo 0 (h*t),F l)=0
  rw [←(innerSL ℝ x).integral_comp_comm hI]
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun l=>by change ⟪x,F l⟫_ℝ=0;rw [real_inner_comm];exact proj_tangent hn hx _

set_option maxHeartbeats 2800000 in
/-- The sample bound is the original intrinsic stress energy on the
short primitive. The angular sample is obtained from the same smooth
stress by an actual measurable trace-one normal law. -/
theorem common_short_intrinsic_primitive (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    {M h : ℝ} (hM : 0 ≤ M) (hh : h ∈ Ioc 0 1)
    (hAngle : ∀ β ∈ Ioc (0:ℝ) 1, mixedTime T β (RoundNormal.angularIHat n hn ρ A) W W F ≤ ENNReal.ofReal M) :
    let J t x := stressHeatPrimitiveGradient (weighted ρ) Q.weight t (h*t) x
    let b : ℝ := (1/2:ℝ)^(199/800:ℝ)
    let P : ℝ := (3/2)*C*s*h^(199/400:ℝ)
    let K : ℝ≥0∞ := ENNReal.ofReal M+
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*ENNReal.ofReal (∫x,commonRelativeStrain Q x ∂weighted ρ)
    (∫⁻t,∫⁻x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (J t x),J t x⟫_ℝ) ∂weighted ρ ∂logTime T) ≤
      2*ENNReal.ofReal P*K*ENNReal.ofReal ((1-b)⁻¹)^2 := by
  intro J b P K
  obtain ⟨r,ν,hm,hN⟩:=smoothPair_normal_sampling hn pair
  have hR (x:PhysicalSphere n):(∀i,0≤r x i)∧∑i,r x i=1:=⟨(hN x).1,(hN x).2.1⟩
  have hν (x:PhysicalSphere n)(i:Fin (n+2)):= (hN x).2.2.1 i
  have hB (x:PhysicalSphere n):= (hN x).2.2.2
  have H:=common_short_projected_whole Q B m hW hWL hLaw r ν (fun i=>(hm i).1) (fun i=>(hm i).2) hR hν hB hM hh hAngle
  let τ:=weighted ρ
  let S:=PhysicalSphere n
  let σ:=Q.law.comap (Subtype.val : S→Amb n)
  have hWi:Integrable W τ:=(commonWeight_integrable Q B.hs.le).congr hWL.symm
  have hWm:Measurable (Function.uncurry (fun _ : ℝ=>W)):=hW.meas.comp measurable_snd
  obtain ⟨G,hG,hGE⟩:=variable_stress_primitive_gradient_borel hn pair (T:=T)
    hWm (fun t=>h*t) (measurable_const.mul measurable_id)
    (fun _ _=>hWi)
  have hEq (t:ℝ)(ht:t∈Ioc 0 T)(x:Amb n):G (t,x)=J t x:=by
    unfold J
    rw [hGE t ht,stressHeatPrimitiveGradient_congr hWL]
  have hMap:σ.map (Subtype.val:S→Amb n)=Q.law:=
    (map_comap_subtypeVal (isClosed_eq continuous_norm continuous_const).measurableSet Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  have hIntegral (t:ℝ)(ht:t∈Ioc 0 T):
      (∫⁻x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (J t x),J t x⟫_ℝ) ∂τ)=
       ∫⁻x:S,ENNReal.ofReal (F t x.val*(∑i,r x i*‖commonShortProjectedPrimitive Q h t x.val (sphereBivector n x.val (ν x i))‖^2)) ∂σ:=by
    let Z:=fun x:Amb n=>ENNReal.ofReal (F t x*⟪A x (G (t,x)),G (t,x)⟫_ℝ)
    have hZ:Measurable Z:=by
      unfold Z
      have hG':Measurable (fun x:Amb n=>G (t,x)):=hG.comp (measurable_const.prodMk measurable_id)
      have hC:Continuous (fun z:End n×Amb n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
      have hCM:Measurable (fun x:Amb n=>A x (G (t,x))):=hC.measurable.comp (pair.2.1.continuous.measurable.prodMk hG')
      exact ((m.meas.comp (measurable_const.prodMk measurable_id)).mul
        (hCM.inner hG')).ennreal_ofReal
    have hS:∀x:S,(∑i,r x i*‖commonShortProjectedPrimitive Q h t x.val (sphereBivector n x.val (ν x i))‖^2)=
        ⟪A x.val (J t x.val),J t x.val⟫_ℝ:=by
      intro x
      unfold commonShortProjectedPrimitive
      rw [←roundBivectorStressQuad_eq_normal_sum hn x.2 (r x) (ν x) (hν x) (hR x).2 (hB x),
        roundBivectorStressQuad_at_tangent hn pair x.2 (common_short_primitive_tangent Q B.hs ht.1 hh x.2)]
    calc
      _=∫⁻x,ENNReal.ofReal (Q.weight x)*Z x ∂τ:=by
        apply lintegral_congr_ae
        filter_upwards [pair.2.2.1.2.1] with x hx
        unfold Z
        rw [hEq t ht,mul_assoc,ENNReal.ofReal_mul ((Q.weight_bounded B.hs.le).1 x)]
      _=∫⁻x,Z x ∂Q.law:=by
        unfold CommonPhysicalSources.law
        rw [lintegral_withDensity_eq_lintegral_mul₀ ((Q.weight_bounded B.hs.le).2.1.aemeasurable.ennreal_ofReal) hZ.aemeasurable]
        rfl
      _=∫⁻x:S,Z x.val ∂σ:=by rw [←lintegral_map hZ measurable_subtypeVal,hMap]
      _=_:=by
        apply lintegral_congr
        intro x
        unfold Z
        rw [hEq t ht,hS]
  refine (lintegral_congr_ae (ae_time T |>.mono hIntegral)).trans_le H

end YauGap.Geometry
