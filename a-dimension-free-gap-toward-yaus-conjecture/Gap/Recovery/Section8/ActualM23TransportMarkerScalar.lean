module
public import Gap.Recovery.Section8.ActualM23UnboundedWeakMultiplier
public import Gap.Core.Transport.Density
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1900000 in
theorem actual_M23_transport_marker_scalar (hs:0<s){δ M B:ℝ}(hδ:0<δ)(hM:0≤M)(hB:0≤B)
    (G:Lp ℝ 2 (weighted ρ))(hG:∀ᵐx∂weighted ρ,|G x|≤B)(hGW:∀ᵐx∂weighted ρ,(G x)^2≤M*Q.weight x)
    {V:Amb n→ℝ}{dV:Amb n→Amb n}(hV:VolumeHOne V dV):
    let U:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    let F:=roundH2Value U
    let dF:=roundH2Gradient U
    (∫⁻x,ENNReal.ofReal ((F x)^2*V x^2)∂weighted ρ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖dF x‖^2*V x^2)∂round n)≤
    ENNReal.ofReal M*(∫⁻x,‖V x‖ₑ^2∂Q.law)+ENNReal.ofReal (4*δ*B^2)*ENNReal.ofReal (s*(∫x,‖dV x‖^2∂round n)):=by
  intro U F dF
  obtain ⟨hi,hj,hBnd⟩:=actual_M23_unbounded_weak_multiplier hn p pair hs hδ hB G hG hV
  let τ:=weighted ρ
  let μ:=round n
  have hGW₀:0≤ᵐ[τ](fun x=>G x^2*V x^2):=ae_of_all _ fun x=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG₁:Integrable (fun x=>G x^2*V x^2) τ:=by
    have hI:Integrable (fun x=>V x^2) τ:=(hV.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable_sq
    refine (hI.const_mul (B^2)).mono' (((Lp.aestronglyMeasurable G).pow 2).mul ((hV.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).aestronglyMeasurable.pow 2)) ?_
    filter_upwards [hG] with x hx
    have hG₂:(G x)^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hG₂ (sq_nonneg _)
  have hVg:Integrable (fun x=>‖dV x‖^2) μ:=hV.2.1.integrable_norm_pow (p:=2) (by norm_num)
  have hA₀:0≤(∫x,F x^2*V x^2∂τ):=integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB₀:0≤(∫x,‖dF x‖^2*V x^2∂μ):=integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hGrad₀:0≤∫x,‖dV x‖^2∂μ:=integral_nonneg fun _=>sq_nonneg _
  have hWB:(∫⁻x,ENNReal.ofReal (G x^2*V x^2)∂τ)≤ENNReal.ofReal M*(∫⁻x,‖V x‖ₑ^2∂Q.law):=by
    unfold CommonPhysicalSources.law
    have hW:Measurable Q.weight:=by
      unfold CommonPhysicalSources.weight commonWeight
      exact Finset.measurable_sum _ fun zz hi=>((continuous_posPow 4).measurable.comp
        ((Lp.stronglyMeasurable (weightedH2Value p (Q.component zz).u)).measurable.sub measurable_const)).const_mul _
    have hVm:AEMeasurable (fun x=>‖V x‖ₑ^2) τ:=((hV.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hW.ennreal_ofReal.aemeasurable hVm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hGW] with x hx
    have he:ENNReal.ofReal (G x^2*V x^2)≤ENNReal.ofReal ((M*Q.weight x)*V x^2):=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    refine he.trans_eq ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (mul_nonneg hM ((Q.weight_bounded hs.le).1 x)),ENNReal.ofReal_mul hM,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs,mul_assoc]
  have he:(∫⁻x,ENNReal.ofReal (F x^2*V x^2)∂τ)+ENNReal.ofReal (δ*s)*(∫⁻x,ENNReal.ofReal (‖dF x‖^2*V x^2)∂μ)=
      ENNReal.ofReal ((∫x,F x^2*V x^2∂τ)+δ*s*(∫x,‖dF x‖^2*V x^2∂μ)):=by
    rw [ENNReal.ofReal_add hA₀ (mul_nonneg (mul_nonneg hδ.le hs.le) hB₀),ENNReal.ofReal_mul (mul_nonneg hδ.le hs.le),ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x=>mul_nonneg (sq_nonneg _) (sq_nonneg _)),ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal hBnd).trans ?_
  rw [ENNReal.ofReal_add (integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by positivity) hGrad₀),
    ofReal_integral_eq_lintegral_ofReal hG₁ hGW₀]
  refine add_le_add hWB ?_
  rw [←ENNReal.ofReal_mul (by positivity :0≤4*δ*B^2)]
  apply le_of_eq;congr 1;ring
end YauGap.Recovery
